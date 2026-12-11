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
  (fun (τ, ⟨e⟩) => (τ, ⟨ m e ⟩)) '' T

/--
  Splits a list of expressions at its first element that is not yet a value:
  `splitExprList es = (pre, some e, post)` means `es = pre ++ e :: post`, every element of `pre`
  is a value and `e` is not. If all elements are values, the result is `(es, none, [])`.
-/
def splitExprList (es : List RExp) (p : RExp → Bool) : (List RExp × (Option RExp) × List RExp) := match es with
| [] => ([], none, [])
| e :: es' =>
    if p e
      then (e :: (splitExprList es' p).1, (splitExprList es' p).2.1, (splitExprList es' p).2.2)
      else ([], some e, es')

/-- `splitExprList` really splits the list: `es = pre ++ e :: post`. -/
theorem splitExprList_eq {es pre post : List RExp} {e : RExp} {p : RExp → Bool}
    (h : splitExprList es p = (pre, some e, post)) : es = pre ++ e :: post := by
  fun_induction splitExprList es p generalizing pre <;> grind [splitExprList]

/-- The expression picked by `splitExprList` is an element of the list. Used for termination of `eval`. -/
theorem splitExprList_mem {es pre post : List RExp} {e : RExp} {p : RExp → Bool}
    (h : splitExprList es p = (pre, some e, post)) : e ∈ es := by
  simp [splitExprList_eq h]

/-- If not every element satisfies `p`, `splitExprList` finds one that does not. -/
theorem splitExprList_some {es : List RExp} {p : RExp → Bool} (h : ¬ es.all p = true) :
    ∃ pre e post, splitExprList es p = (pre, some e, post) := by
  fun_induction splitExprList es p with
  | case1 => simp at h
  | case2 _ _ he ih =>
    obtain ⟨pre, e, post, h'⟩ := ih (by simpa [he] using h)
    simp [h']
  | case3 => simp

abbrev HoleExp := RExp → RExp

def nextExp (e : RExp) (stop : RExp → Bool) : RExp × HoleExp := match e with
| .v vl => (.v vl, id)
| .x y => (.x y, id)
| .not e' =>
    if e'.isValue
      then (.not e', id)
      else
        let (e'', he) := nextExp e' RExp.isValue
        (e'', .not ∘ he)
| .block [] e' =>
  if e'.isValue
    then (.block [] e', id)
    else
      let (e'', he) := nextExp e' RExp.isValue
      (e'', (.block [] ·) ∘ he)
| .block ((.decl x e) :: s) e' =>
  if e.isValue
    then (.block ((.decl x e) :: s) e', id)
    else
      let (e'', he) := nextExp e RExp.isValue
      (e'', fun y => .block ((.decl x (he y)) :: s) e')
| .block ((.expr e1) :: s) e2 =>
  if e1.isValue
    then (.block ((.expr e1) :: s) e2, id)
    else
      let (e'', he) := nextExp e1 RExp.isValue
      (e'', fun x => .block ((.expr (he x)) :: s) e2)
| .ife e1 e2 e3 =>
    if e1.isValue
      then (.ife e1 e2 e3, id)
      else
        let (e', he) := nextExp e1 RExp.isValue
        (e', (.ife · e2 e3) ∘ he)
| .assign ae e =>
  if e.isValue ∧ ae.isAssignVal
    then (.assign ae e, id)
    else if ¬e.isValue
      then
        let (e', he) := nextExp e RExp.isValue
        (e', (.assign ae ·) ∘ he)
      else
        let (ae', he) := nextExp ae RExp.isAssignVal
        (ae', (.assign · e) ∘ he)
| .loop lbl body => (.loop lbl body, id)
| .lframe lbl e =>
  if e.isValue
    then (.lframe lbl e, id)
    else -- TODO: handle break/continue
      let (e', he) := nextExp e RExp.isValue
      (e', (.lframe lbl ·) ∘ he)
| .panic => (.panic, id)
| .op e1 o e2 =>
  if e1.isValue ∧ e2.isValue
    then (.op e1 o e2, id)
    else if ¬e1.isValue
      then
        let (e', he) := nextExp e1 RExp.isValue
        (e', (.op · o e2) ∘ he)
      else
        let (e', he) := nextExp e2 RExp.isValue
        (e', (.op e1 o ·) ∘ he)
| .refS e1 =>
  if e1.isPlace
    then (.refS e1, id)
    else
      let (e', he) := nextExp e1 RExp.isPlace
      (e', .refS ∘ he)
| .refM e1 =>
  if e1.isPlace
    then (.refM e1, id)
    else
      let (e', he) := nextExp e1 RExp.isPlace
      (e', .refM ∘ he)
| .tuple es =>
  if es.all stop
    then (.tuple es, id)
    else match h : splitExprList es stop with
      | (es1, some e1, es2) =>
        have : e1 ∈ es := splitExprList_mem h
        let (e', he) := nextExp e1 stop
        (e', fun x => .tuple (es1 ++ [he x] ++ es2))
      | (_, none, _) => panic! "unreachable: some element does not satisfy `stop`"
| .arr es =>
  if es.all stop
    then (.arr es, id)
    else match h : splitExprList es stop with
      | (es1, some e1, es2) =>
        have : e1 ∈ es := splitExprList_mem h
        let (e', he) := nextExp e1 stop
        (e', fun x => .arr (es1 ++ [he x] ++ es2))
      | (_, none, _) => panic! "unreachable: some element does not satisfy `stop`"
| .index e1 e2 =>
  if stop e1 ∧ e2.isValue
    then (.index e1 e2, id)
    else if ¬ stop e1
      then
        let (e', he) := nextExp e1 stop
        (e', (.index · e2) ∘ he)
      else
        let (e', he) := nextExp e2 RExp.isValue
        (e', (.index e1 ·) ∘ he)
| .enumerate e1 n =>
  if e1.isValue
    then (.enumerate e1 n, id)
    else
      let (e', he) := nextExp e1 RExp.isValue
      (e', (.enumerate · n) ∘ he)
| .call foo es =>
  if es.all RExp.isValue
    then (.call foo es, id)
    else match h : splitExprList es RExp.isValue with
      | (es1, some e1, es2) =>
        have : e1 ∈ es := splitExprList_mem h
        let (e', he) := nextExp e1 RExp.isValue
        (e', fun x => .call foo (es1 ++ [he x] ++ es2))
      | (_, none, _) => panic! "unreachable: some element does not satisfy `stop`"
| .get i => (.get i, id)
termination_by e

/--
  Local evaluation function. Returns the set of continuation traces for one evaluation step
  of `e` in state `σ`.
-/
def eval (P : RProg) (σ : SymState) (e : RExp) : Set ContTr := match e with
  -- val
  | .v _   => ∅
  -- pv
  | .x y => {(singleton σ, ⟨ .v (σ.find! y).asVal! ⟩)}
  -- not
  | .not (.v (.b true)) => {(singleton σ, ⟨ .v (.b false) ⟩ )}
  | .not (.v (.b false)) => {(singleton σ, ⟨ .v (.b true) ⟩ )}
  | .not (.v _) => panic! "only boolean values are allowed"
  | .not e' => replaceCont (eval P σ e') .not
  -- block
  | .block [] (.v vl) => {(singleton σ, ⟨.v vl⟩)}
  | .block [] e2 => replaceCont (eval P σ e2) (.block [] ·)
  | .block (.decl x (.v vl) :: s) e2 =>
    {([TraceElem.state σ, TraceElem.state (σ.insert x' (.val vl))], ⟨(RExp.block s e2).rename x x'⟩) | (x' : RVar) (_ : ¬(x' ∈ σ.dom))}
  | .block (.decl x e :: s) e2 =>
    replaceCont (eval P σ e) (fun y => .block (.decl x y :: s) e2)
  | .block (.expr (.v _) :: s) e2 => {(singleton σ, ⟨.block s e2⟩)}
  | .block (.expr e1 :: s) e2 => replaceCont (eval P σ e1) (fun x => .block (.expr x :: s) e2)
  -- ref s
  | .refS (.x y) => {(singleton σ, ⟨ .v (.refS (Place.pV y) b) ⟩) | (b : BId) (_ : σ.containsBId b = false)}
  | .refS e' => replaceCont (eval P σ e') .refS
  -- ref m
  | .refM (.x y) => {(singleton σ, ⟨ .v (.refM (Place.pV y) b) ⟩) | (b : BId) (_ : σ.containsBId b = false)}
  | .refM e' => replaceCont (eval P σ e') .refM
  -- addition
  | .op (.v (.z n1)) ROp.add (.v (.z n2)) =>
      if n1 + n2 ≤ 255
        then {(singleton σ, ⟨ .v (.z (n1 + n2)) ⟩ )}
        else {(singleton σ, ⟨ .panic ⟩ )}
  | .op (.v (.z _)) ROp.add (.v _) => panic! "cannot add number and other value"
  | .op (.v _) ROp.add (.v _) => panic! "cannot only add numbers"
  | .op (.v v1) ROp.add e2 => replaceCont (eval P σ e2) (.op (.v v1) ROp.add ·)
  | .op e1 ROp.add e2 => replaceCont (eval P σ e1) (.op · ROp.add e2)
  -- subtraction
  | .op (.v (.z n1)) ROp.sub (.v (.z n2)) =>
      if n1 - n2 ≥ 0
        then {(singleton σ, ⟨ .v (.z (n1 - n2)) ⟩ )}
        else {(singleton σ, ⟨ .panic ⟩ )}
  | .op (.v (.z _)) ROp.sub (.v _) => panic! "cannot subtract number and other value"
  | .op (.v _) ROp.sub (.v _) => panic! "cannot only subtract numbers"
  | .op (.v v1) ROp.sub e2 => replaceCont (eval P σ e2) (.op (.v v1) ROp.sub ·)
  | .op e1 ROp.sub e2 => replaceCont (eval P σ e1) (.op · ROp.sub e2)
  -- multiplication
  | .op (.v (.z n1)) ROp.mul (.v (.z n2)) =>
      if n1 * n2 ≤ 255
        then {(singleton σ, ⟨ .v (.z (n1 * n2)) ⟩ )}
        else {(singleton σ, ⟨ .panic ⟩ )}
  | .op (.v (.z _)) ROp.mul (.v _) => panic! "cannot multiply number and other value"
  | .op (.v _) ROp.mul (.v _) => panic! "cannot only multiply numbers"
  | .op (.v v1) ROp.mul e2 => replaceCont (eval P σ e2) (.op (.v v1) ROp.mul ·)
  | .op e1 ROp.mul e2 => replaceCont (eval P σ e1) (.op · ROp.mul e2)
  -- if then else
  | .ife (.v (.b true)) e2 _ => {(singleton σ, ⟨ e2 ⟩ )}
  | .ife (.v (.b false)) _ e3 => {(singleton σ, ⟨ e3 ⟩ )}
  | .ife (.v _) _ _ => panic! "expected boolean condition"
  | .ife e1 e2 e3 => replaceCont (eval P σ e1) (.ife · e2 e3)
  -- assignments
  | .assign (.x y) (.v vl) => {([TraceElem.state σ, TraceElem.state (σ.insert y (.val vl))], ⟨ .unit ⟩)}
  | .assign e1 (.v vl) =>
    if e1.isAssignVal
      -- destructuring assignment to a tuple/array of places, as in `evalN`
      then panic! "unreachable"
      else replaceCont (eval P σ e1) (.assign · (.v vl))
  | .assign e1 e2 => replaceCont (eval P σ e2) (.assign e1 ·)
  -- loop
  | .loop lbl body => {(singleton σ, ⟨.lframe lbl body⟩)}
  | .lframe lbl (.v _) => {(singleton σ, ⟨(P.getLoop lbl).get!⟩)}
  -- TODO: handle break/continue
  | .lframe lbl e => replaceCont (eval P σ e) (.lframe lbl ·)
  -- panic
  | .panic => {([.event σ EventMarker.panicEv σ], ⟨ .v (.tuple []) ⟩)}
  -- tuples and arrays: evaluate the leftmost element that is not yet a value
  | .tuple es => match h : splitExprList es RExp.isValue with
    | (pre, some e', post) =>
        have : e' ∈ es := splitExprList_mem h
        replaceCont (eval P σ e') (fun x => .tuple (pre ++ [x] ++ post))
    | (_, none, _) => match es.mapM RExp.asValue with
      | some vs => {(singleton σ, ⟨ .v (.tuple vs) ⟩)}
      | none => panic! "unreachable: tuple element is neither a value nor evaluable"
  | .arr es => match h : splitExprList es RExp.isValue with
    | (pre, some e', post) =>
        have : e' ∈ es := splitExprList_mem h
        replaceCont (eval P σ e') (fun x => .arr (pre ++ [x] ++ post))
    | (_, none, _) => match es.mapM RExp.asValue with
      | some vs => {(singleton σ, ⟨ .v (.arr vs) ⟩)}
      | none => panic! "unreachable: array element is neither a value nor evaluable"
  | .index (.v (.arr vs)) (.v (.z i)) =>
    if hi : i ≥ 0 ∧ vs.length > i
      then
        let f : Fin vs.length := ⟨i.toNat, by omega⟩
        {(singleton σ, ⟨.v (vs.get f)⟩)}
      else {(singleton σ, ⟨.panic⟩)}
  | .index (.v _) (.v _) => panic! "unreachable"
  | .index (.v vl) e2 => replaceCont (eval P σ e2) (.index (.v vl) ·)
  | .index e1 e2 => replaceCont (eval P σ e1) (.index · e2)
  | .enumerate (.v vl) n => {(singleton σ, ⟨.v (.arr (List.replicate n vl))⟩)}
  | .enumerate e1 n => replaceCont (eval P σ e1) (.enumerate · n)
  | .call foo es => match h : splitExprList es RExp.isValue with
    | (pre, some e', post) =>
      have : e' ∈ es := splitExprList_mem h
      replaceCont (eval P σ e') (fun x => .call foo (pre ++ [x] ++ post))
    | (_, none, _) => match es.mapM RExp.asValue with
      | some vs => {([.event σ (EventMarker.invEv foo i vs) σ], ⟨ .get i ⟩) | (i : CId)}
      | none => panic! "unreachable: tuple element is neither a value nor evaluable"
  | .get i => {(SymTrace.compREvX σ i X, ⟨.x X⟩) | (X : LVar) (_ : ¬ X ∈ σ.dom)}
termination_by e

/--
  `nextExp` never returns a larger expression, and it either stops at `e` itself
  or descends into a strictly smaller subexpression. Used for termination of `evalN`.
-/
theorem nextExp_sizeOf (e : RExp) (stop : RExp → Bool) :
    sizeOf (nextExp e stop).1 ≤ sizeOf e ∧
      ((nextExp e stop).1 = e ∨ sizeOf (nextExp e stop).1 < sizeOf e) := by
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

/--
  Base step of `evalN`: evaluates an expression whose evaluation does not need to descend into a
  subexpression first (a redex), i.e. one for which `nextExp` returns the expression itself.
-/
def evalBase (P : RProg) (σ : SymState) (e : RExp) : Set ContTr := match e with
  | .v _ => ∅
  | .x y => {(singleton σ, ⟨ .v (σ.find! y).asVal! ⟩)}
  | .not (.v (.b true)) => {(singleton σ, ⟨ .v (.b false) ⟩ )}
  | .not (.v (.b false)) => {(singleton σ, ⟨ .v (.b true) ⟩ )}
  | .not (.v _) => panic! "only boolean values are allowed"
  | .block [] (.v vl) => {(singleton σ, ⟨.v vl⟩)}
  | .block (.decl x (.v vl) :: s) e2 =>
    {([TraceElem.state σ, TraceElem.state (σ.insert x' (.val vl))], ⟨(RExp.block s e2).rename x x'⟩) | (x' : RVar) (_ : ¬(x' ∈ σ.dom))}
  | .block (.expr (.v _) :: s) e2 => {(singleton σ, ⟨.block s e2⟩)}
  | .refS (.x y) => {(singleton σ, ⟨ .v (.refS (Place.pV y) b) ⟩) | (b : BId) (_ : σ.containsBId b = false)}
  | .refM (.x y) => {(singleton σ, ⟨ .v (.refM (Place.pV y) b) ⟩) | (b : BId) (_ : σ.containsBId b = false)}
  | .op (.v (.z n1)) ROp.add (.v (.z n2)) =>
    if n1 + n2 ≤ 255
      then {(singleton σ, ⟨ .v (.z (n1 + n2)) ⟩ )}
      else {(singleton σ, ⟨ .panic ⟩ )}
  | .op (.v (.z _)) ROp.add (.v _) => panic! "cannot add number and other value"
  | .op (.v _) ROp.add _ => panic! "cannot only add numbers"
  | .op (.v (.z n1)) ROp.sub (.v (.z n2)) =>
    if n1 - n2 ≥ 0
      then {(singleton σ, ⟨ .v (.z (n1 - n2)) ⟩ )}
      else {(singleton σ, ⟨ .panic ⟩ )}
  | .op (.v (.z _)) ROp.sub (.v _) => panic! "cannot subtract number and other value"
  | .op (.v _) ROp.sub _ => panic! "cannot only subtract numbers"
  | .op (.v (.z n1)) ROp.mul (.v (.z n2)) =>
    if n1 * n2 ≤ 255
      then {(singleton σ, ⟨ .v (.z (n1 * n2)) ⟩ )}
      else {(singleton σ, ⟨ .panic ⟩ )}
  | .op (.v (.z _)) ROp.mul (.v _) => panic! "cannot multiply number and other value"
  | .op (.v _) ROp.mul _ => panic! "cannot only multiply numbers"
  -- if then else
  | .ife (.v (.b true)) e2 _ => {(singleton σ, ⟨ e2 ⟩ )}
  | .ife (.v (.b false)) _ e3 => {(singleton σ, ⟨ e3 ⟩ )}
  | .ife (.v _) _ _ => panic! "expected boolean condition"
  | .assign (.x y) (.v vl) => {([TraceElem.state σ, TraceElem.state (σ.insert y (.val vl))], ⟨ .unit ⟩)}
  | .loop lbl body => {(singleton σ, ⟨.lframe lbl body⟩)}
  | .lframe lbl (.v _) => {(singleton σ, ⟨(P.getLoop lbl).get!⟩)}
  | .panic => {([.event σ EventMarker.panicEv σ], ⟨ .v (.tuple []) ⟩)}
  | .index (.v (.arr vs)) (.v (.z i)) =>
    if hi : i ≥ 0 ∧ vs.length > i
      then
        let f : Fin vs.length := ⟨i.toNat, by omega⟩
        {(singleton σ, ⟨.v (vs.get f)⟩)}
      else {(singleton σ, ⟨.panic⟩)}
  | .enumerate (.v vl) n => {(singleton σ, ⟨.v (.arr (List.replicate n vl))⟩)}
  | .call foo es => match es.mapM RExp.asValue with
    | some vs => {([.event σ (EventMarker.invEv foo i vs) σ], ⟨.get i⟩) | (i : CId)}
    | none => panic! "unreachable"
  | .get i => {(SymTrace.compREvX σ i X, ⟨.x X⟩) | (X : LVar) (_ : ¬X ∈ σ.dom)}
  | _ => panic! "unreachable"

def evalN (P : RProg) (σ : SymState) (e : RExp) : Set ContTr :=
  match h : nextExp e RExp.isValue with
  | (e', he) =>
    if hid : e' = e
      then evalBase P σ e
      else
        have : sizeOf e' < sizeOf e := by
          have := (nextExp_sizeOf e RExp.isValue).2
          rw [h] at this
          exact this.resolve_left hid
        replaceCont (evalN P σ e') he
termination_by sizeOf e

/--
  Decomposes `e` into the redex that `evalN` evaluates and the hole (evaluation context) it is
  plugged back into, by following `nextExp` until it selects the expression itself.
-/
def decompose (e : RExp) : RExp × HoleExp :=
  match h : nextExp e RExp.isValue with
  | (e', he) =>
    if hid : e' = e
      then (e, id)
      else
        have : sizeOf e' < sizeOf e := by
          have := (nextExp_sizeOf e RExp.isValue).2
          rw [h] at this
          exact this.resolve_left hid
        ((decompose e').1, he ∘ (decompose e').2)
termination_by sizeOf e

section Examples

/-- `replaceCont` maps a singleton set of continuation traces to a singleton. -/
@[simp] theorem replaceCont_singleton (c : ContTr) (m : RExp → RExp) :
    replaceCont {c} m = {(c.1, ⟨ m c.2.expr ⟩)} := by
  simp [replaceCont]

private abbrev σb : SymState := SymState.empty.insert "b" (SVal.val (.b false))

private abbrev P0 : RProg := RProg.prog [] (RFunc.func "main" [] (.panic))

-- Example 3.2
example : eval P0 σb (.x "b") = {(singleton σb, ⟨ .v (.b false) ⟩)} := by
  simp [eval]; rfl
example : eval P0 σb (.not (.v (.b false))) = {(singleton σb, ⟨ .v (.b true) ⟩)} := by
  simp [eval]
example : eval P0 σb (.not (.x "b")) = {(singleton σb, ⟨ .not (.v (.b false)) ⟩)} := by
  simp [eval]; rfl
example : evalN P0 σb (.x "b") = {(singleton σb, ⟨ .v (.b false) ⟩)} := by
  rw [evalN]; simp [nextExp]; rfl
example : evalN P0 σb (.not (.v (.b false))) = {(singleton σb, ⟨ .v (.b true) ⟩)} := by
  rw [evalN]; simp [nextExp, evalBase, RExp.isValue, RExp.asValue]
example : evalN P0 σb (.not (.x "b")) = {(singleton σb, ⟨ .not (.v (.b false)) ⟩)} := by
  rw [evalN]; simp [nextExp, RExp.isValue, RExp.asValue]
  rw [evalN]; simp only [nextExp, dite_true]; simp [evalBase]; rfl

-- Example 3.3
example : eval P0 (SymState.empty.insert "arr" (SVal.val (.arr [.z 8, .z 8, .z 8]))) (.refM (.x "arr"))
    = {(singleton (SymState.empty.insert "arr" (SVal.val (.arr [.z 8, .z 8, .z 8]))),
        ⟨ .v (.refM (Place.pV "arr") b) ⟩) | (b : BId)} := by
  simp [eval, SVal.containsBId, Val.containsBId]

-- Example 3.4
example : eval P0 σb (.assign (.x "c") (.not (.x "b")))
    = {(singleton σb, ⟨ .assign (.x "c") (.not (.v (.b false))) ⟩)} := by
  simp [eval]; rfl
example : eval P0 σb (.assign (.x "c") (.not (.v (.b false))))
    = {(singleton σb, ⟨ .assign (.x "c") (.v (.b true)) ⟩)} := by
  simp [eval]
example : eval P0 σb (.assign (.x "c") (.v (.b true)))
    = {([TraceElem.state σb, TraceElem.state (σb.insert "c" (.val (.b true)))], ⟨ RExp.unit ⟩)} := by
  simp [eval]

end Examples
