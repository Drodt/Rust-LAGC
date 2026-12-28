import Std
import Lean.Data.AssocList
import Mathlib.Data.Set.Image
import RustLAGC.Structures.Value.Basic
import RustLAGC.Structures.State.Basic
import RustLAGC.Structures.Trace.Basic
import RustLAGC.Structures.Rust.Basic
import RustLAGC.Eval.Basic

open Std
open Lean

open SVal
open SymTrace

open Val
open RStmt

/--
  Local evaluation function. Returns the set of continuation traces for one evaluation step
  of `e` in state `σ`.

  This follows the old version in the paper and only serves as a baseline.
-/
def evalOld (σ : SymState) (e : RExp) (used : Used := .none) : Set ContTr :=
  match e with
  -- val
  | .v _ => ∅
  -- pv
  | .x y => {(singleton σ, ⟨.v (σ.find! y).asVal! ⟩)}
  -- not
  | .not (.v (.b true)) => {(singleton σ, ⟨.v (.b false)⟩)}
  | .not (.v (.b false)) => {(singleton σ, ⟨.v (.b true)⟩)}
  | .not (.v _) => panic! "only boolean values are allowed"
  | .not e' => replaceCont (evalOld σ e' used) .not
  -- block
  | .block [] (.v vl) xs => {([.state σ, .state (σ.removeAll xs)], ⟨.v vl⟩)}
  | .block [] e2 xs =>
      let e' := (nextExp e2 RExp.isValue).1
      if e'.leavesBlock then
        {([.state σ, .state (σ.removeAll xs)], ⟨e'⟩)}
      else
        replaceCont (evalOld σ e2 used) (.block [] · xs)
  | .block (.decl x (.v vl) :: s) e2 xs =>
      {(
        [TraceElem.state σ, TraceElem.state (σ.insert x' (.val vl))],
        ⟨.block (s.map (RStmt.rename · x x')) (e2.rename x x') (xs ++ [x'])⟩
      ) |
        (x' : RVar)
        (_ : x' ∉ σ.dom ∧ x' ∉ (RExp.block s e2).declVars ∧ used.var x' = false)
      }
  | .block (.decl x e :: s) e2 xs =>
      let e' := (nextExp e RExp.isValue).1
      if e'.leavesBlock then
        {([.state σ, .state (σ.removeAll xs)], ⟨e'⟩)}
      else
        replaceCont (evalOld σ e used) (fun y => .block (.decl x y :: s) e2 xs)
  | .block (.expr (.v _) :: s) e2 xs => {(singleton σ, ⟨.block s e2 xs⟩)}
  | .block (.expr e1 :: s) e2 xs =>
      let e' := (nextExp e1 RExp.isValue).1
      if e'.leavesBlock then
        {([.state σ, .state (σ.removeAll xs)], ⟨e'⟩)}
      else
        replaceCont (evalOld σ e1 used) (fun x => .block (.expr x :: s) e2 xs)
  -- ref s
  | .refS (.x y) =>
      {(singleton σ, ⟨.v (.refS (Place.pV y) b)⟩) |
        (b : BId) (_ : σ.containsBId b = false ∧ used.bid b = false)
      }
  | .refS e' => replaceCont (evalOld σ e' used) .refS
  -- ref m
  | .refM (.x y) =>
      {(singleton σ, ⟨.v (.refM (Place.pV y) b)⟩) |
        (b : BId) (_ : σ.containsBId b = false ∧ used.bid b = false)
      }
  | .refM e' => replaceCont (evalOld σ e' used) .refM
  -- addition
  | .op (.v (.z n1)) ROp.add (.v (.z n2)) =>
      if n1 + n2 ≤ 255 then
        {(singleton σ, ⟨.v (.z (n1 + n2))⟩)}
      else
        {(singleton σ, ⟨.panic⟩)}
  | .op (.v (.z _)) ROp.add (.v _) => panic! "cannot add number and other value"
  | .op (.v _) ROp.add (.v _) => panic! "can only add numbers"
  | .op (.v v1) ROp.add e2 => replaceCont (evalOld σ e2 used) (.op (.v v1) ROp.add ·)
  | .op e1 ROp.add e2 => replaceCont (evalOld σ e1 used) (.op · ROp.add e2)
  -- subtraction
  | .op (.v (.z n1)) ROp.sub (.v (.z n2)) =>
      if n1 - n2 ≥ 0 then
        {(singleton σ, ⟨.v (.z (n1 - n2))⟩)}
      else
        {(singleton σ, ⟨.panic⟩)}
  | .op (.v (.z _)) ROp.sub (.v _) => panic! "cannot subtract number and other value"
  | .op (.v _) ROp.sub (.v _) => panic! "can only subtract numbers"
  | .op (.v v1) ROp.sub e2 => replaceCont (evalOld σ e2 used) (.op (.v v1) ROp.sub ·)
  | .op e1 ROp.sub e2 => replaceCont (evalOld σ e1 used) (.op · ROp.sub e2)
  -- multiplication
  | .op (.v (.z n1)) ROp.mul (.v (.z n2)) =>
      if n1 * n2 ≤ 255 then
        {(singleton σ, ⟨.v (.z (n1 * n2))⟩)}
      else
        {(singleton σ, ⟨.panic⟩)}
  | .op (.v (.z _)) ROp.mul (.v _) => panic! "cannot multiply number and other value"
  | .op (.v _) ROp.mul (.v _) => panic! "can only multiply numbers"
  | .op (.v v1) ROp.mul e2 => replaceCont (evalOld σ e2 used) (.op (.v v1) ROp.mul ·)
  | .op e1 ROp.mul e2 => replaceCont (evalOld σ e1 used) (.op · ROp.mul e2)
  -- less-or-equal
  | .op (.v (.z n1)) ROp.le (.v (.z n2)) =>
      {(singleton σ, ⟨.v (.b (n1 ≤ n2))⟩)}
  | .op (.v (.z _)) ROp.le (.v _) => panic! "cannot compare number and other value"
  | .op (.v _) ROp.le (.v _) => panic! "can only compare numbers"
  | .op (.v v1) ROp.le e2 => replaceCont (evalOld σ e2 used) (.op (.v v1) ROp.le ·)
  | .op e1 ROp.le e2 => replaceCont (evalOld σ e1 used) (.op · ROp.le e2)
  -- if then else
  | .ife (.v (.b true)) e2 _ => {(singleton σ, ⟨e2⟩)}
  | .ife (.v (.b false)) _ e3 => {(singleton σ, ⟨e3⟩)}
  | .ife (.v _) _ _ => panic! "expected boolean condition"
  | .ife e1 e2 e3 => replaceCont (evalOld σ e1 used) (.ife · e2 e3)
  -- assignments
  | .assign (.x y) (.v vl) =>
      {([TraceElem.state σ, TraceElem.state (σ.insert y (.val vl))], ⟨.unit⟩)}
  | .assign e1 (.v vl) =>
      if e1.isAssignVal
        -- destructuring assignment to a tuple/array of places, as in `evalN`
        then
        panic! "unreachable"
      else
        replaceCont (evalOld σ e1 used) (.assign · (.v vl))
  | .assign e1 e2 => replaceCont (evalOld σ e2 used) (.assign e1 ·)
  -- loop
  | .loop lbl body => {(singleton σ, ⟨.lframe lbl body body⟩)}
  | .lframe lbl body (.v _) => {(singleton σ, ⟨.loop lbl body⟩)}
  | .lframe lbl body e =>
      match (nextExp e RExp.isValue).1 with
      | .brk lbl' (.v vl) =>
          if lbl == lbl' then
            {(singleton σ, ⟨.v vl⟩)}
          else
            {(singleton σ, ⟨.brk lbl' (.v vl)⟩)}
      | .cont lbl' =>
          if lbl == lbl' then
            {(singleton σ, ⟨.loop lbl body⟩)}
          else
            {(singleton σ, ⟨.cont lbl'⟩)}
      | _ => replaceCont (evalOld σ e used) (.lframe lbl body ·)
  -- panic
  | .panic => {([.event σ EventMarker.panicEv σ], ⟨.v (.tuple [])⟩)}
  -- tuples and arrays: evaluate the leftmost element that is not yet a value
  | .tuple es =>
      match h : splitExprList es RExp.isValue with
      | (pre, some e', post) =>
          have : e' ∈ es := splitExprList_mem h
          replaceCont (evalOld σ e' used) (fun x => .tuple (pre ++ [x] ++ post))
      | (_, none, _) =>
          match es.mapM RExp.asValue with
          | some vs => {(singleton σ, ⟨.v (.tuple vs)⟩)}
          | none => panic! "unreachable: tuple element is neither a value nor evaluable"
  | .arr es =>
      match h : splitExprList es RExp.isValue with
      | (pre, some e', post) =>
          have : e' ∈ es := splitExprList_mem h
          replaceCont (evalOld σ e' used) (fun x => .arr (pre ++ [x] ++ post))
      | (_, none, _) =>
          match es.mapM RExp.asValue with
          | some vs => {(singleton σ, ⟨.v (.arr vs)⟩)}
          | none => panic! "unreachable: array element is neither a value nor evaluable"
  | .index (.v (.arr vs)) (.v (.z i)) =>
      if hi : i ≥ 0 ∧ vs.length > i then
        let f : Fin vs.length := ⟨i.toNat, by omega⟩
        {(singleton σ, ⟨.v (vs.get f)⟩)}
      else
        {(singleton σ, ⟨.panic⟩)}
  | .index (.v _) (.v _) => panic! "unreachable"
  | .index (.v vl) e2 => replaceCont (evalOld σ e2 used) (.index (.v vl) ·)
  | .index e1 e2 => replaceCont (evalOld σ e1 used) (.index · e2)
  | .enumerate (.v vl) n => {(singleton σ, ⟨.v (.arr (List.replicate n vl))⟩)}
  | .enumerate e1 n => replaceCont (evalOld σ e1 used) (.enumerate · n)
  | .call foo es =>
      match h : splitExprList es RExp.isValue with
      | (pre, some e', post) =>
          have : e' ∈ es := splitExprList_mem h
          replaceCont (evalOld σ e' used) (fun x => .call foo (pre ++ [x] ++ post))
      | (_, none, _) =>
          match es.mapM RExp.asValue with
          | some vs => {([.event σ (EventMarker.invEv foo i vs) σ], ⟨.get i⟩) | (i : CId)}
          | none => panic! "unreachable: tuple element is neither a value nor evaluable"
  | .get i =>
      {(SymTrace.compREvX σ i X, ⟨.block [] (.x X) [X]⟩) |
        (X : LVar) (_ : X ∉ σ.dom ∧ used.var X = false)
      }
  | .ret (.v vl) => {(SymTrace.retEv σ vl, ⟨.unit⟩)}
  | .ret e => replaceCont (evalOld σ e used) .ret
  | .brk lbl e => replaceCont (evalOld σ e used) (.brk lbl ·)
  | .tplField (.v (.tuple vs)) n =>
      if hn : vs.length > n then
        let f : Fin vs.length := ⟨n, by omega⟩
        {(singleton σ, ⟨.v (vs.get f)⟩)}
      else
        panic! "malformed expression"
  | .tplField (.v _) _ => panic! "malformed expression"
  | .tplField e n => replaceCont (evalOld σ e used) (.tplField · n)
  | .mtch (.v vl) (⟨pat, e⟩ :: arms) =>
      match patMatch pat σ vl with
      | some _ => matchArm σ vl pat e used
      | none => {(singleton σ, ⟨.mtch (.v vl) arms⟩)}
  | .mtch e arms => replaceCont (evalOld σ e used) (.mtch · arms)
  | _ => panic! "unreachable"
termination_by e

private abbrev σb : SymState := SymState.empty.insert "b" (SVal.val (.b false))

private abbrev P0 : RProg := RProg.prog [] (RFunc.func "main" [] (.panic))

-- Example 3.2
example : evalOld σb (.x "b") = {(singleton σb, ⟨.v (.b false)⟩)} := by
  simp [evalOld]

example : evalOld σb (.not (.v (.b false))) = {(singleton σb, ⟨.v (.b true)⟩)} := by
  simp [evalOld]

example : evalOld σb (.not (.x "b")) = {(singleton σb, ⟨.not (.v (.b false))⟩)} := by
  simp [evalOld]

-- Example 3.3
example
    : evalOld (SymState.empty.insert "arr" (SVal.val (.arr [.z 8, .z 8, .z 8])))
        (.refM (.x "arr"))
      = {(
          singleton (SymState.empty.insert "arr" (SVal.val (.arr [.z 8, .z 8, .z 8]))),
          ⟨.v (.refM (Place.pV "arr") b)⟩
        ) |
          (b : BId)
        } := by
  simp [evalOld, SVal.containsBId, Val.containsBId]

-- Example 3.4
example
    : evalOld σb (.assign (.x "c") (.not (.x "b")))
      = {(singleton σb, ⟨.assign (.x "c") (.not (.v (.b false)))⟩)} := by
  simp [evalOld]

example
    : evalOld σb (.assign (.x "c") (.not (.v (.b false))))
      = {(singleton σb, ⟨.assign (.x "c") (.v (.b true))⟩)} := by
  simp [evalOld]

example
    : evalOld σb (.assign (.x "c") (.v (.b true)))
      = {(
          [TraceElem.state σb, TraceElem.state (σb.insert "c" (.val (.b true)))],
          ⟨RExp.unit⟩
        )} := by
  simp [evalOld]
