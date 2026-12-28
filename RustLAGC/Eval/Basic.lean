/-
  Work Package A3

  Based on section 3.1
-/

import Std
import Lean.Data.AssocList
import Mathlib.Data.Set.Image
import RustLAGC.Structures.Value.Basic
import RustLAGC.Structures.State.Basic
import RustLAGC.Structures.Trace.Basic
import RustLAGC.Structures.Rust.Basic

open Std
open Lean

open SVal
open SymTrace

open Val
open RStmt

abbrev ContTr := SymTrace × ContMarker

instance : Repr ContTr where
  reprPrec c _ := repr c.1 ++ " · " ++ repr c.2

/-- Applies `m` to the continuation marker of every continuation trace in `T`. -/
def replaceCont (T : Set ContTr) (m : RExp → RExp) : Set ContTr :=
  (fun (τ, ⟨e⟩) => (τ, ⟨m e⟩)) '' T

/--
  Splits a list of expressions at its first element that is not yet a value:
  `splitExprList es = (pre, some e, post)` means `es = pre ++ e :: post`, every element of `pre`
  is a value and `e` is not. If all elements are values, the result is `(es, none, [])`.
-/
def splitExprList (es : List RExp) (p : RExp → Bool)
    : (List RExp × (Option RExp) × List RExp) :=
  match es with
  | [] => ([], none, [])
  | e :: es' =>
      if p e then
        (
          e :: (splitExprList es' p).1,
          (splitExprList es' p).2.1,
          (splitExprList es' p).2.2
        )
      else
        ([], some e, es')

/-- `splitExprList` really splits the list: `es = pre ++ e :: post`. -/
theorem splitExprList_eq {es pre post : List RExp} {e : RExp} {p : RExp → Bool}
    (h : splitExprList es p = (pre, some e, post))
    : es = pre ++ e :: post := by
  fun_induction splitExprList es p generalizing pre <;> grind [splitExprList]

/-- The expression picked by `splitExprList` is an element of the list. Used for termination of `eval`. -/
theorem splitExprList_mem {es pre post : List RExp} {e : RExp} {p : RExp → Bool}
    (h : splitExprList es p = (pre, some e, post))
    : e ∈ es := by
  simp [splitExprList_eq h]

/-- If not every element satisfies `p`, `splitExprList` finds one that does not. -/
theorem splitExprList_some {es : List RExp} {p : RExp → Bool} (h : ¬ es.all p = true)
    : ∃ pre e post, splitExprList es p = (pre, some e, post) := by
  fun_induction splitExprList es p with
  | case1 => simp at h
  | case2 _ _ he ih =>
    obtain ⟨pre, e, post, h'⟩ := ih (by simpa [he] using h)
    simp [h']
  | case3 => simp

-- Sec. 3.1.1
abbrev HoleExp := RExp → RExp

-- Sec 3.1.1 and App. A
set_option wf.preprocess false in
def nextExp (e : RExp) (stop : RExp → Bool) : RExp × HoleExp :=
  match e with
  | .v vl => (.v vl, id)
  | .x y => (.x y, id)
  | .not e' =>
      if e'.isValue then
        (.not e', id)
      else
        let (e'', he) := nextExp e' RExp.isValue
        (e'', .not ∘ he)
  | .block [] e' xs =>
      if e'.isValue then
        (.block [] e' xs, id)
      else
        let (e'', he) := nextExp e' RExp.isValue
        -- a jump out of the block or a panic removes the innermost block around it
        if e''.leavesBlock then
          (.block [] e' xs, id)
        else
          (e'', (.block [] · xs) ∘ he)
  | .block ((.decl x e) :: s) e' xs =>
      if e.isValue then
        (.block ((.decl x e) :: s) e' xs, id)
      else
        let (e'', he) := nextExp e RExp.isValue
        if e''.leavesBlock then
          (.block ((.decl x e) :: s) e' xs, id)
        else
          (e'', fun y => .block ((.decl x (he y)) :: s) e' xs)
  | .block ((.expr e1) :: s) e2 xs =>
      if e1.isValue then
        (.block ((.expr e1) :: s) e2 xs, id)
      else
        let (e'', he) := nextExp e1 RExp.isValue
        if e''.leavesBlock then
          (.block ((.expr e1) :: s) e2 xs, id)
        else
          (e'', fun x => .block ((.expr (he x)) :: s) e2 xs)
  | .ife e1 e2 e3 =>
      if e1.isValue then
        (.ife e1 e2 e3, id)
      else
        let (e', he) := nextExp e1 RExp.isValue
        (e', (.ife · e2 e3) ∘ he)
  | .assign ae e =>
      if e.isValue ∧ ae.isAssignVal then
        (.assign ae e, id)
      else if ¬e.isValue then
        let (e', he) := nextExp e RExp.isValue
        (e', (.assign ae ·) ∘ he)
      else
        let (ae', he) := nextExp ae RExp.isAssignVal
        (ae', (.assign · e) ∘ he)
  | .loop lbl body => (.loop lbl body, id)
  | .lframe lbl body e =>
      if e.isValue then
        (.lframe lbl body e, id)
      else
        let (e', he) := nextExp e RExp.isValue
        -- a break or continue is resolved by the innermost loop frame around it
        if e'.isBreakValOrContinue then
          (.lframe lbl body e, id)
        else
          (e', (.lframe lbl body ·) ∘ he)
  | .panic => (.panic, id)
  | .op e1 o e2 =>
      if e1.isValue ∧ e2.isValue then
        (.op e1 o e2, id)
      else if ¬e1.isValue then
        let (e', he) := nextExp e1 RExp.isValue
        (e', (.op · o e2) ∘ he)
      else
        let (e', he) := nextExp e2 RExp.isValue
        (e', (.op e1 o ·) ∘ he)
  | .refS e1 =>
      if e1.isPlace then
        (.refS e1, id)
      else
        let (e', he) := nextExp e1 RExp.isPlace
        (e', .refS ∘ he)
  | .refM e1 =>
      if e1.isPlace then
        (.refM e1, id)
      else
        let (e', he) := nextExp e1 RExp.isPlace
        (e', .refM ∘ he)
  | .tuple es =>
      if es.all stop then
        (.tuple es, id)
      else
        match h : splitExprList es stop with
        | (es1, some e1, es2) =>
            have : e1 ∈ es := splitExprList_mem h
            let (e', he) := nextExp e1 stop
            (e', fun x => .tuple (es1 ++ [he x] ++ es2))
        | (_, none, _) => panic! "unreachable: some element does not satisfy `stop`"
  | .arr es =>
      if es.all stop then
        (.arr es, id)
      else
        match h : splitExprList es stop with
        | (es1, some e1, es2) =>
            have : e1 ∈ es := splitExprList_mem h
            let (e', he) := nextExp e1 stop
            (e', fun x => .arr (es1 ++ [he x] ++ es2))
        | (_, none, _) => panic! "unreachable: some element does not satisfy `stop`"
  | .index e1 e2 =>
      if stop e1 ∧ e2.isValue then
        (.index e1 e2, id)
      else if ¬ stop e1 then
        let (e', he) := nextExp e1 stop
        (e', (.index · e2) ∘ he)
      else
        let (e', he) := nextExp e2 RExp.isValue
        (e', (.index e1 ·) ∘ he)
  | .enumerate e1 n =>
      if e1.isValue then
        (.enumerate e1 n, id)
      else
        let (e', he) := nextExp e1 RExp.isValue
        (e', (.enumerate · n) ∘ he)
  | .call foo es =>
      if es.all RExp.isValue then
        (.call foo es, id)
      else
        match h : splitExprList es RExp.isValue with
        | (es1, some e1, es2) =>
            have : e1 ∈ es := splitExprList_mem h
            let (e', he) := nextExp e1 RExp.isValue
            (e', fun x => .call foo (es1 ++ [he x] ++ es2))
        | (_, none, _) => panic! "unreachable: some element does not satisfy `stop`"
  | .get i => (.get i, id)
  | .ret e1 =>
      if e1.isValue then
        (.ret e1, id)
      else
        let (e', he) := nextExp e1 RExp.isValue
        (e', (.ret ·) ∘ he)
  | .brk lbl e1 =>
      if e1.isValue then
        (.brk lbl e1, id)
      else
        let (e', he) := nextExp e1 RExp.isValue
        (e', (.brk lbl ·) ∘ he)
  | .cont lbl => (.cont lbl, id)
  | .tplField e1 n =>
      if e1.isValue then
        (.tplField e1 n, id)
      else
        let (e', he) := nextExp e1 RExp.isValue
        (e', (.tplField · n) ∘ he)
  | .mtch e1 arms =>
      if e1.isValue then
        (.mtch e1 arms, id)
      else
        let (e', he) := nextExp e1 RExp.isValue
        (e', (.mtch · arms) ∘ he)
termination_by e

/--
  `nextExp` never returns a larger expression, and it either stops at `e` itself
  or descends into a strictly smaller subexpression. Used for termination of `evalN`.
-/
theorem nextExp_sizeOf (e : RExp) (stop : RExp → Bool)
    : sizeOf (nextExp e stop).1 ≤ sizeOf e
      ∧ ((nextExp e stop).1 = e ∨ sizeOf (nextExp e stop).1 < sizeOf e) := by
  fun_induction nextExp e stop <;> simp_all
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
    | (exfalso
       obtain ⟨_, _, _, h'⟩ := splitExprList_some (by simpa using ‹∃ x, x ∈ _ ∧ _›)
       simp_all)
    | (exfalso -- `call`: `simp_all` unfolded `isValue` in the hypothesis
       obtain ⟨x, hx, hv⟩ := ‹∃ x, x ∈ _ ∧ _›
       obtain ⟨_, _, _, h'⟩ := splitExprList_some (p := RExp.isValue) fun hall => by
         have := List.all_eq_true.mp hall x hx
         cases x <;> simp_all [RExp.isValue]
       simp_all)

-- Sec. 3.1.6
@[simp]
def patMatch : RPat → SymState → Val → Option SymState
  | .wild, σ, _ => some σ
  | .v vl, σ, v => if vl == v then some σ else none
  | .pv x, σ, v => σ.updateVar x (.val v)
  | .or p1 p2, σ, v => (patMatch p1 σ v).or (patMatch p2 σ v)

/--
  The names that rules with fresh names must not pick, apart from the ones in the state `σ`. The local
  rules cannot see them, so the global semantics provides them (see `Config.used`).

  - `bid b`: the borrow identifier `b` occurs in the whole expression, on the call stack or in a value
    that is being returned. Rules (14) and (15) must not pick it, so that references created by different
    expressions are distinct. In `f(&x, &x)`, the first reference is not in the state when the second one
    is created.
  - `var x`: the variable `x` has been in the state earlier in the trace. Rules (31), (34), (36) and (38)
    must not pick it, even if rule (40) has dropped it from the state again.

  Why old variables are excluded: in `{ let r = { let x = true; &x }; let y = true; () }`, the inner block
  drops `x`, but `r` still refers to it. If rule (38) could give `y` the old name of `x`, then `r` would
  suddenly refer to `y`, and Lemma 3.23, (53), would be false: with any other name for `y`, the reference
  stays dangling.

  Rust simply does not allow such cases: the borrow checker rejects this program ("`x` does not live long
  enough"), and in general every use of a dangling reference. But neither the semantics nor `RProg.wf`
  includes a borrow checker, so (53) also has to hold for these programs. Rust only accepts a dangling
  reference that is never used again, as in `r = &z; { let x = true; r = &x; } let y = true;`. It has no
  effect there, but it stays in the state, which (53) compares.
-/
structure Used where
  bid : BId → Bool
  var : LVar → Bool

/-- No names are excluded; for the local evaluation of a single expression. -/
def Used.none : Used := ⟨fun _ => false, fun _ => false⟩

@[simp] theorem Used.none_bid (b : BId) : Used.none.bid b = false := rfl
@[simp] theorem Used.none_var (x : LVar) : Used.none.var x = false := rfl

/--
  Rule (31) for a matching arm, except that the variables of the pattern are renamed to fresh ones, as
  (38) does for declarations. The paper keeps their names, so they could overwrite another variable:
  in `fn f(n) { match 5 { y => n } }`, rule (34) may have renamed `n` to `y`.

  The new names must not occur in the state or be `used` (see `Used`), and must not be bound again in the
  scope of the renaming, which is the body of the arm. Declarations elsewhere do not matter: they are
  renamed to names that are not in the state when they are evaluated.

  The body becomes a block with the variables of the pattern as its scope, so that rule (40) drops them.
-/
def matchArm (σ : SymState) (vl : Val) (pat : RPat) (e : RExp) (used : Used := .none)
    : Set ContTr :=
  {(
    [.state σ, .state σ'],
    ⟨.block [] (e.renameAll (pat.vars.zip Xs)) (pat.renameAll (pat.vars.zip Xs)).vars⟩
  ) |
    (Xs : List LVar) (σ' : SymState) (_ : Xs.length = pat.vars.length)
    (_ : ∀ X ∈ Xs, X ∉ σ.dom ∧ X ∉ pat.vars ∧ X ∉ e.declVars ∧ used.var X = false)
    (_ : Xs.Nodup)
    (_ : patMatch (pat.renameAll (pat.vars.zip Xs)) σ vl = some σ')
  }

/--
  Base step of `evalN`: evaluates an expression whose evaluation does not need to descend into a
  subexpression first (a redex), i.e. one for which `nextExp` returns the expression itself.

  Fresh names are neither in `σ` nor in `used`, see `Used`.
-/
def evalBase (σ : SymState) (e : RExp) (used : Used := .none) : Set ContTr :=
  match e with
  -- (4)
  | .v _ => ∅
  -- (5)
  | .x y => {(singleton σ, ⟨.v (σ.find! y).asVal! ⟩)}
  -- (7)
  | .not (.v (.b true)) => {(singleton σ, ⟨.v (.b false)⟩)}
  | .not (.v (.b false)) => {(singleton σ, ⟨.v (.b true)⟩)}
  | .not (.v _) => panic! "only boolean values are allowed"
  -- (40)
  | .block [] (.v vl) xs => {([.state σ, .state (σ.removeAll xs)], ⟨.v vl⟩)}
  -- (37, 38) combined. The declaration does not bind the variables in `xs`, so they are not renamed. In
  -- the paper, the renaming also covers them. This makes no difference, because their names were fresh
  | .block (.decl x (.v vl) :: s) e2 xs =>
      {(
        [TraceElem.state σ, TraceElem.state (σ.insert x' (.val vl))],
        ⟨.block (s.map (RStmt.rename · x x')) (e2.rename x x') (xs ++ [x'])⟩
      ) |
        (x' : RVar)
        (_ : x' ∉ σ.dom ∧ x' ∉ (RExp.block s e2).declVars ∧ used.var x' = false)
      }
  -- (39)
  | .block (.expr (.v _) :: s) e2 xs => {(singleton σ, ⟨.block s e2 xs⟩)}
  -- a jump out of the block or a panic is evaluated next: the block is removed and its variables are
  -- dropped, as in (40). The paper keeps the block in (43) and (44), and has no such rule for `return`
  -- and `panic!()`, so the variables would stay in the state.
  | .block s e xs =>
      let e' := (nextExp (RExp.blockHead s e) RExp.isValue).1
      if e'.leavesBlock then
        {([.state σ, .state (σ.removeAll xs)], ⟨e'⟩)}
      else
        panic! "unreachable"
  -- (14)
  | .refS (.x y) =>
      {(singleton σ, ⟨.v (.refS (Place.pV y) b)⟩) |
        (b : BId) (_ : σ.containsBId b = false ∧ used.bid b = false)
      }
  -- (15)
  | .refM (.x y) =>
      {(singleton σ, ⟨.v (.refM (Place.pV y) b)⟩) |
        (b : BId) (_ : σ.containsBId b = false ∧ used.bid b = false)
      }
  -- (12)
  | .op (.v (.z n1)) ROp.add (.v (.z n2)) =>
      if n1 + n2 ≤ 255 then
        {(singleton σ, ⟨.v (.z (n1 + n2))⟩)}
      else
        {(singleton σ, ⟨.panic⟩)}
  | .op (.v (.z _)) ROp.add (.v _) => panic! "cannot add number and other value"
  | .op (.v _) ROp.add _ => panic! "can only add numbers"
  | .op (.v (.z n1)) ROp.sub (.v (.z n2)) =>
      if n1 - n2 ≥ 0 then
        {(singleton σ, ⟨.v (.z (n1 - n2))⟩)}
      else
        {(singleton σ, ⟨.panic⟩)}
  | .op (.v (.z _)) ROp.sub (.v _) => panic! "cannot subtract number and other value"
  | .op (.v _) ROp.sub _ => panic! "can only subtract numbers"
  | .op (.v (.z n1)) ROp.mul (.v (.z n2)) =>
      if n1 * n2 ≤ 255 then
        {(singleton σ, ⟨.v (.z (n1 * n2))⟩)}
      else
        {(singleton σ, ⟨.panic⟩)}
  | .op (.v (.z _)) ROp.mul (.v _) => panic! "cannot multiply number and other value"
  | .op (.v _) ROp.mul _ => panic! "can only multiply numbers"
  | .op (.v (.z n1)) ROp.le (.v (.z n2)) =>
      {(singleton σ, ⟨.v (.b (n1 ≤ n2))⟩)}
  | .op (.v (.z _)) ROp.le (.v _) => panic! "cannot compare number and other value"
  | .op (.v _) ROp.le _ => panic! "can only compare numbers"
  -- (30)
  | .ife (.v (.b true)) e2 _ => {(singleton σ, ⟨e2⟩)}
  | .ife (.v (.b false)) _ e3 => {(singleton σ, ⟨e3⟩)}
  | .ife (.v _) _ _ => panic! "expected boolean condition"
  -- (19)
  | .assign (.x y) (.v vl) =>
      {([TraceElem.state σ, TraceElem.state (σ.insert y (.val vl))], ⟨.unit⟩)}
  -- (42)
  | .loop lbl body => {(singleton σ, ⟨.lframe lbl body body⟩)}
  -- (45)
  | .lframe lbl body (.v _) => {(singleton σ, ⟨.loop lbl body⟩)}
  | .lframe lbl body e =>
      match (nextExp e RExp.isValue).1 with
      -- (43), generalized: the break may be anywhere in evaluation position; the hole is discarded. All
      -- blocks between the frame and the break have already been removed
      | .brk lbl' (.v vl) =>
          if lbl == lbl' then
            {(singleton σ, ⟨.v vl⟩)}
          else
            {(singleton σ, ⟨.brk lbl' (.v vl)⟩)}
      -- (44), generalized likewise; a continue to an outer loop first leaves this frame
      | .cont lbl' =>
          if lbl == lbl' then
            {(singleton σ, ⟨.loop lbl body⟩)}
          else
            {(singleton σ, ⟨.cont lbl'⟩)}
      | _ => panic! "unreachable"
  -- (41)
  | .panic => {([.event σ EventMarker.panicEv σ], ⟨.v (.tuple [])⟩)}
  -- (29)
  | .index (.v (.arr vs)) (.v (.z i)) =>
      if hi : i ≥ 0 ∧ vs.length > i then
        let f : Fin vs.length := ⟨i.toNat, by omega⟩
        {(singleton σ, ⟨.v (vs.get f)⟩)}
      else
        {(singleton σ, ⟨.panic⟩)}
  -- (27)
  | .enumerate (.v vl) n => {(singleton σ, ⟨.v (.arr (List.replicate n vl))⟩)}
  -- (32)
  | .call foo es =>
      match es.mapM RExp.asValue with
      | some vs => {([.event σ (EventMarker.invEv foo i vs) σ], ⟨.get i⟩) | (i : CId)}
      | none => panic! "unreachable"
  -- (36), with a block that drops `X` once its value has been read
  | .get i =>
      {(SymTrace.compREvX σ i X, ⟨.block [] (.x X) [X]⟩) |
        (X : LVar) (_ : X ∉ σ.dom ∧ used.var X = false)
      }
  -- (35)
  | .ret (.v vl) => {(SymTrace.retEv σ vl, ⟨.unit⟩)}
  -- (28) for tuples
  | .tplField (.v (.tuple vs)) n =>
      if hn : vs.length > n then
        let f : Fin vs.length := ⟨n, by omega⟩
        {(singleton σ, ⟨.v (vs.get f)⟩)}
      else
        panic! "malformed expression"
  | .tplField (.v _) _ => panic! "malformed expression"
  -- (31)
  | .mtch (.v vl) (⟨pat, e⟩ :: arms) =>
      match patMatch pat σ vl with
      | some _ => matchArm σ vl pat e used
      | none => {(singleton σ, ⟨.mtch (.v vl) arms⟩)}
  | _ => panic! "unreachable"

-- (6)
def eval (σ : SymState) (e : RExp) (used : Used := .none) : Set ContTr :=
  match h : nextExp e RExp.isValue with
  | (e', he) =>
      if hid : e' = e then
        evalBase σ e used
      else
        have : sizeOf e' < sizeOf e := by
          have := (nextExp_sizeOf e RExp.isValue).2
          rw [h] at this
          exact this.resolve_left hid
        replaceCont (eval σ e' used) he
termination_by sizeOf e

/--
  Decomposes `e` into the redex that `evalN` evaluates and the hole (evaluation context) it is
  plugged back into, by following `nextExp` until it selects the expression itself.
-/
def decompose (e : RExp) : RExp × HoleExp :=
  match h : nextExp e RExp.isValue with
  | (e', he) =>
      if hid : e' = e then
        (e, id)
      else
        have : sizeOf e' < sizeOf e := by
          have := (nextExp_sizeOf e RExp.isValue).2
          rw [h] at this
          exact this.resolve_left hid
        ((decompose e').1, he ∘ (decompose e').2)
termination_by sizeOf e

/--
  Rule (34). As for `matchArm`, the new names must not be bound in the scope of the renaming, the body
  of the function. They must also differ from all parameters, which are renamed one after the other.

  The body becomes a block with the parameters as its scope, so that they are dropped at the end.
-/
def evalFn (σ : SymState) (foo : RFunc) (used : Used := .none) : Set ContTr :=
  {(
    SymTrace.invREvX σ foo.iden i Xs,
    ⟨.block [] (foo.exp.renameAll (foo.par.zip Xs)) Xs⟩
  ) |
    (i : CId) (Xs : List LVar) (_ : Xs.length == foo.par.length)
    (_ : Xs.all (¬σ.dom.contains ·))
    (_ : Xs.Nodup)
    (_ : ∀ X ∈ Xs, X ∉ foo.par ∧ X ∉ foo.exp.declVars ∧ used.var X = false)
  }

section Examples

/-- `replaceCont` maps a singleton set of continuation traces to a singleton. -/
@[simp]
theorem replaceCont_singleton (c : ContTr) (m : RExp → RExp)
    : replaceCont {c} m = {(c.1, ⟨m c.2.expr⟩)} := by
  simp [replaceCont]

private abbrev σ0 : SymState := SymState.empty
private abbrev σ1 : SymState := σ0.insert "b" (SVal.val (.b false))
private abbrev σ2 : SymState := σ1.insert "c" (SVal.val (.b true))
private abbrev σ3 : SymState := σ2.insert "f" (SVal.val (.z 24))
private abbrev σ4 : SymState := σ3.insert "arr" (SVal.val (.arr [.z 8, .z 8, .z 8]))

private abbrev P0 : RProg := RProg.prog [] (RFunc.func "main" [] (.panic))

-- Example 3.1; TODO: add `set_all`
private abbrev fnFac : RFunc :=
  RFunc.func "fac" ["n"]
    (.block
      [.expr
        (.ret
          (.ife
            (.op (.x "n") .le (.v (.z 1)))
            (.v (.z 1))
            (.block
              [
                .decl "left" (.x "n"),
                .decl "right" (.call "fac" [.op (.x "n") .sub (.v (.z 1))])
              ]
              (.op (.x "left") .mul (.x "right")))))]
      .unit)

private abbrev P1 : RProg :=
  RProg.prog
    [fnFac]
    (RFunc.func "main" []
      (.block
        [
          .decl "b" (.v (.b false)),
          .decl "c" (.not (.x "b")),
          .decl "f" (.call "fac" [.v (.z 4)]),
          .expr (.ret .unit)
        ]
        .unit))

-- Example 3.2
example : eval σ1 (.x "b") = {(singleton σ1, ⟨.v (.b false)⟩)} := by
  rw [eval]; simp [nextExp]; rfl

example : eval σ1 (.not (.v (.b false))) = {(singleton σ1, ⟨.v (.b true)⟩)} := by
  rw [eval]; simp [nextExp, evalBase]

example : eval σ1 (.not (.x "b")) = {(singleton σ1, ⟨.not (.v (.b false))⟩)} := by
  rw [eval]; simp [nextExp]
  rw [eval]; simp only [nextExp, dite_true]; simp [evalBase]

-- Example 3.3
example
    : eval (SymState.empty.insert "arr" (SVal.val (.arr [.z 8, .z 8, .z 8])))
        (.refM (.x "arr"))
      = {(
          singleton (SymState.empty.insert "arr" (SVal.val (.arr [.z 8, .z 8, .z 8]))),
          ⟨.v (.refM (Place.pV "arr") b)⟩
        ) |
          (b : BId)
        } := by
  rw [eval]; simp [nextExp, RExp.isPlace, evalBase]

-- Example 3.4
example
    : eval σ1 (.assign (.x "c") (.not (.x "b")))
      = {(singleton σ1, ⟨.assign (.x "c") (.not (.v (.b false)))⟩)} := by
  rw [eval]; simp [nextExp, *]
  rw [eval]; simp only [nextExp]; simp [evalBase]

example
    : eval σ1 (.assign (.x "c") (.not (.v (.b false))))
      = {(singleton σ1, ⟨.assign (.x "c") (.v (.b true))⟩)} := by
  rw [eval]; simp [nextExp, *]
  rw [eval]; simp only [nextExp]; simp [evalBase]

example
    : eval σ1 (.assign (.x "c") (.v (.b true)))
      = {(
          [TraceElem.state σ1, TraceElem.state (σ1.insert "c" (.val (.b true)))],
          ⟨RExp.unit⟩
        )} := by
  rw [eval]; simp [nextExp, evalBase]

-- Example 3.5
private abbrev σ5 := SymState.empty.insert "n" (SVal.val (.z 4))

example
    : eval σ5
        (.ife (.op (.x "n") .le (.v (.z 1)))
          (.v (.z 1))
          (.block
            [
              .decl "left" (.x "n"),
              .decl "right" (.call "fac" [.op (.x "n") .sub (.v (.z 1))])
            ]
            (.op (.x "left") .mul (.x "right"))))
      = {(
          singleton σ5,
          ⟨.ife
            (.op (.v (.z 4)) .le (.v (.z 1)))
            (.v (.z 1))
            (.block
              [
                .decl "left" (.x "n"),
                .decl "right" (.call "fac" [.op (.x "n") .sub (.v (.z 1))])
              ]
              (.op (.x "left") .mul (.x "right")))⟩
        )} := by
  rw [eval]; simp [nextExp]
  rw [eval]; simp [nextExp, evalBase]

example
    : eval σ3
        (.ife (.op (.v (.z 4)) .le (.v (.z 1)))
          (.v (.z 1))
          (.block
            [
              .decl "left" (.x "n"),
              .decl "right" (.call "fac" [.op (.x "n") .sub (.v (.z 1))])
            ]
            (.op (.x "left") .mul (.x "right"))))
      = {(
          singleton σ3,
          ⟨.ife
            (.v (.b false))
            (.v (.z 1))
            (.block
              [
                .decl "left" (.x "n"),
                .decl "right" (.call "fac" [.op (.x "n") .sub (.v (.z 1))])
              ]
              (.op (.x "left") .mul (.x "right")))⟩
        )} := by
  rw [eval]; simp [nextExp]
  rw [eval]; simp [nextExp, evalBase]

example
    : eval σ3
        (.ife (.v (.b false))
          (.v (.z 1))
          (.block
            [
              .decl "left" (.x "n"),
              .decl "right" (.call "fac" [.op (.x "n") .sub (.v (.z 1))])
            ]
            (.op (.x "left") .mul (.x "right"))))
      = {(
          singleton σ3,
          ⟨.block
            [
              .decl "left" (.x "n"),
              .decl "right" (.call "fac" [.op (.x "n") .sub (.v (.z 1))])
            ]
            (.op (.x "left") .mul (.x "right"))⟩
        )} := by
  rw [eval]; simp [nextExp]
  rw [evalBase, SymTrace.singleton]

-- Example 3.6
example
    : eval σ1 (.call "fac" [.v (.z 4)])
      = {([.event σ1 (EventMarker.invEv "fac" i [.z 4]) σ1], ⟨.get i⟩) | (i : CId)} := by
  rw [eval]; simp [nextExp, evalBase]

example
    : evalFn σ1 fnFac
      = {(
          [.event σ1 (EventMarker.invREvX "fac" i [X]) (σ1.updateVar X SVal.sym)],
          ⟨.block [] (fnFac.exp.rename "n" X) [X]⟩
        ) |
          (i : CId) (X : LVar) (_ : ¬σ1.dom.contains X) (_ : X ∉ ["n", "left", "right"])
        } := by
  ext c
  simp only [evalFn, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, Xs, hlen, hdom, hnd, hfr, rfl⟩
    match Xs, hlen with
    | [X], _ =>
        exact ⟨
          i,
          X,
          by simpa using hdom,
          by simpa [RExp.declVars, RExp.unit] using hfr,
          rfl
        ⟩
  · rintro ⟨i, X, hX, hfr, rfl⟩
    exact ⟨i, [X], rfl, by simpa using hX, by simp, by simpa [RExp.declVars, RExp.unit] using hfr, rfl⟩

-- Example 3.7
private abbrev r1 := eval σ0 (.assign (.x "b") (.v (.b false)))

example : r1 = {([.state σ0, .state σ1], ⟨.unit⟩)} := by
  rw [r1, eval]; simp [nextExp, evalBase]

private abbrev r2 := eval σ1 (.assign (.x "c") (.not (.x "b")))

example : r2 = {(singleton σ1, ⟨.assign (.x "c") (.not (.v (.b false)))⟩)} := by
  rw [r2, eval]; simp [nextExp, eval, evalBase]

private abbrev r3 := eval σ1 (.assign (.x "c") (.not (.v (.b false))))

example : r3 = {(singleton σ1, ⟨.assign (.x "c") (.v (.b true))⟩)} := by
  rw [r3, eval]; simp [nextExp, eval, evalBase]

private abbrev r4 := eval σ1 (.assign (.x "c") (.v (.b true)))

example : r4 = {([.state σ1, .state σ2], ⟨.unit⟩)} := by
  rw [r4, eval]; simp [nextExp, evalBase]

private abbrev r5 := eval σ2 (.assign (.x "f") (.call "fac" [.v (.z 4)]))

example
    : r5
      = {(
          [.event σ2 (EventMarker.invEv "fac" i [.z 4]) σ2],
          ⟨.assign (.x "f") (.get i)⟩
        ) |
          (i : CId)
        } := by
  rw [r5, eval]; simp [nextExp, eval, evalBase, replaceCont, Set.image]

private abbrev r6 := eval σ3 (.assign (.x "arr") (.enumerate (.v (.z 8)) 3))

example : r6 = {([.state σ3], ⟨.assign (.x "arr") (.v (.arr [.z 8, .z 8, .z 8]))⟩)} := by
  rw [r6, eval]; simp [nextExp, eval, evalBase]
-- TODO: add `set_all`

-- Example 3.8
private abbrev σ6 := SymState.empty.insert "n" (SVal.val (.z 1))

private abbrev loopBody : RExp :=
  .block
    [.expr
      (.ife
        (.op (.x "n") .le (.v (.z 0)))
        (.block [] (.brk "l" (.v (.b true))))
        (.block [] .unit))]
    (.assign (.x "n") (.op (.x "n") .sub (.v (.z 1))))

example
    : eval σ6 (.loop "l" loopBody)
      = {(singleton σ6, ⟨.lframe "l" loopBody loopBody⟩)} := by
  rw [eval]; simp [nextExp, evalBase]

example
    : eval σ6 (.lframe "l" loopBody loopBody)
      = {(
          singleton σ6,
          ⟨.lframe "l" loopBody
            (.block
              [.expr
                (.ife
                  (.op (.v (.z 1)) .le (.v (.z 0)))
                  (.block [] (.brk "l" (.v (.b true))))
                  (.block [] .unit))]
              (.assign (.x "n") (.op (.x "n") .sub (.v (.z 1)))))⟩
        )} := by
  rw [eval]; simp [nextExp, eval, evalBase]

example
    : eval (σ6.updateVar "n" (.val (.z 0)))
        (.lframe "l" loopBody (.brk "l" (.v (.b true))))
      = {(singleton (σ6.updateVar "n" (.val (.z 0))), ⟨.v (.b true)⟩)} := by
  rw [eval]; simp [nextExp, evalBase]

-- A break as the final expression of a block, as in line 9 of Listing 1: it first leaves the block
example
    : eval σ6 (.lframe "l" loopBody (.block [] (.brk "l" (.v (.b true)))))
      = {(
          [.state σ6, .state (σ6.removeAll [])],
          ⟨.lframe "l" loopBody (.brk "l" (.v (.b true)))⟩
        )} := by
  rw [eval]; simp [nextExp]
  rw [eval]; simp [nextExp, evalBase]

-- `if` branch in statement position after its condition has been evaluated (Example 3.8): the innermost
-- block is removed first
example (e : RExp)
    : eval σ6
        (.lframe "l" loopBody (.block [.expr (.block [] (.brk "l" (.v (.b true))))] e))
      = {(
          [.state σ6, .state (σ6.removeAll [])],
          ⟨.lframe "l" loopBody (.block [.expr (.brk "l" (.v (.b true)))] e)⟩
        )} := by
  rw [eval]; simp [nextExp]
  rw [eval]; simp [nextExp, evalBase]

-- `{n ≬ let x = break 'l 1; e}` drops `n`
example (e : RExp)
    : eval σ6 (.lframe "l" loopBody (.block [.decl "x" (.brk "l" (.v (.z 1)))] e ["n"]))
      = {(
          [.state σ6, .state .empty],
          ⟨.lframe "l" loopBody (.brk "l" (.v (.z 1)))⟩
        )} := by
  rw [eval]; simp [nextExp]
  rw [eval]; simp [nextExp, evalBase]

-- `1 + continue 'l`
example (b : RExp)
    : eval σ6 (.lframe "l" b (.op (.v (.z 1)) .add (.cont "l")))
      = {(singleton σ6, ⟨.loop "l" b⟩)} := by
  rw [eval]; simp [nextExp, evalBase]

-- a jump to an outer loop only leaves the inner frame; the outer frame resolves it later
example (e b1 b2 : RExp)
    : eval σ6 (.lframe "l1" b1 (.block [.decl "x" (.lframe "l2" b2 (.cont "l1"))] e))
      = {(singleton σ6, ⟨.lframe "l1" b1 (.block [.decl "x" (.cont "l1")] e)⟩)} := by
  rw [eval]; simp [nextExp]
  rw [eval]; simp [nextExp, evalBase]

example (e b1 b2 : RExp)
    : eval σ6
        (.lframe "l1" b1 (.block [.decl "x" (.lframe "l2" b2 (.brk "l1" (.v (.z 1))))] e))
      = {(
          singleton σ6,
          ⟨.lframe "l1" b1 (.block [.decl "x" (.brk "l1" (.v (.z 1)))] e)⟩
        )} := by
  rw [eval]; simp [nextExp]
  rw [eval]; simp [nextExp, evalBase]

-- `{n ≬ return n}` still needs `n`; only `{n ≬ return 1}` drops it
example
    : eval σ6 (.block [] (.ret (.x "n")) ["n"])
      = {(singleton σ6, ⟨.block [] (.ret (.v (.z 1))) ["n"]⟩)} := by
  rw [eval]; simp [nextExp]
  rw [eval]; simp [nextExp, evalBase]

example
    : eval σ6 (.block [] (.ret (.v (.z 1))) ["n"])
      = {([.state σ6, .state .empty], ⟨.ret (.v (.z 1))⟩)} := by
  rw [eval]; simp [nextExp, evalBase]

-- a panic in `{n ≬ 1 + panic!(); e}` drops `n` as well
example (e : RExp)
    : eval σ6 (.block [.expr (.op (.v (.z 1)) .add .panic)] e ["n"])
      = {([.state σ6, .state .empty], ⟨.panic⟩)} := by
  rw [eval]; simp [nextExp, evalBase]

-- `{ let i = 0; 'l: loop { i = i + 1 } }`: the loop restarts with the renamed variable `j`
private abbrev incBody (i : RVar) : RExp := .assign (.x i) (.op (.x i) .add (.v (.z 1)))
private abbrev incLoop (i : RVar) : RExp := .loop "l" (incBody i)

example (σ : SymState) (h : "j" ∉ σ.dom)
    : (
        [.state σ, .state (σ.insert "j" (.val (.z 0)))],
        (⟨.block [] (incLoop "j") ["j"]⟩ : ContMarker)
      )
      ∈ eval σ (.block [.decl "i" (.v (.z 0))] (incLoop "i")) := by
  rw [eval]; simp only [nextExp]; simp [evalBase]
  exact ⟨⟨by simpa using h, by simp [RExp.declVars]⟩, by simp [RExp.rename]⟩

example (σ : SymState)
    : eval σ (.block [] (incLoop "j") ["j"])
      = {(singleton σ, ⟨.block [] (.lframe "l" (incBody "j") (incBody "j")) ["j"]⟩)} := by
  rw [eval]; simp [nextExp]
  rw [eval]; simp [nextExp, evalBase]

example (σ : SymState) (vl : Val)
    : eval σ (.block [] (.lframe "l" (incBody "j") (.v vl)) ["j"])
      = {(singleton σ, ⟨.block [] (incLoop "j") ["j"]⟩)} := by
  rw [eval]; simp [nextExp]
  rw [eval]; simp [nextExp, evalBase]

-- The variable of a pattern gets a fresh name, which must not be bound again in the arm. The arm becomes
-- a block that drops it
example (σ : SymState)
    : eval σ
        (.mtch (.v (.z 5))
          [⟨.pv "y", .block [.decl "z" (.x "y")] (.op (.x "y") .add (.x "z"))⟩])
      = {(
          [.state σ, .state (σ.insert Y (.val (.z 5)))],
          ⟨.block [] (.block [.decl "z" (.x Y)] (.op (.x Y) .add (.x "z"))) [Y]⟩
        ) |
          (Y : LVar) (_ : Y ∉ σ.dom) (_ : Y ≠ "y") (_ : Y ≠ "z")
        } := by
  rw [eval]
  simp only [nextExp, RExp.isValue, RExp.asValue, Option.isSome_some, ite_true, dite_true,
    evalBase, patMatch, matchArm]
  ext c
  constructor
  · rintro ⟨Xs, σ', hlen, hfr, -, hm, rfl⟩
    match Xs, hlen with
    | [Y], _ =>
        obtain ⟨h1, h2, h3⟩ := hfr Y (by simp)
        simp [patMatch] at hm
        subst hm
        exact ⟨
          Y,
          h1,
          by simpa using h2,
          by simpa [RExp.declVars] using h3,
          by simp [RExp.rename, RStmt.rename]
        ⟩
  · rintro ⟨Y, h1, h2, h3, rfl⟩
    refine ⟨[Y], _, rfl, ?_, by simp, by simp [patMatch]; rfl,
      by simp [RExp.rename, RStmt.rename]⟩
    intro X hX
    obtain rfl := List.mem_singleton.mp hX
    exact ⟨h1, by simpa using h2, by simpa [RExp.declVars] using h3⟩

-- Renaming `x` does not affect an arm that binds `x` itself
example : (RArm.mk (.pv "x") (.x "x")).rename "x" "a" = ⟨.pv "x", .x "x"⟩ := by
  simp [RArm.rename]

end Examples
