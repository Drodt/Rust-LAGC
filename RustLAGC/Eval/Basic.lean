/-
  Work Package A3

  Based on section 3.1
-/

import Std
import Lean.Data.AssocList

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

def replaceCont (T : List ContTr) (m : RExp → RExp) : List ContTr :=
  T.map (fun (τ, ⟨e⟩) => (τ, ⟨ m e ⟩))

/--
  Splits a list of expressions at its first element that is not yet a value:
  `splitExprList es = (pre, some e, post)` means `es = pre ++ e :: post`, every element of `pre`
  is a value and `e` is not. If all elements are values, the result is `(es, none, [])`.
-/
def splitExprList (es : List RExp) : (List RExp × (Option RExp) × List RExp) := match es with
| [] => ([], none, [])
| e :: es' =>
    if e.isValue
      then (e :: (splitExprList es').1, (splitExprList es').2.1, (splitExprList es').2.2)
      else ([], some e, es')

/-- The expression picked by `splitExprList` is an element of the list. Used for termination of `eval`. -/
theorem splitExprList_mem {es pre post : List RExp} {e : RExp}
    (h : splitExprList es = (pre, some e, post)) : e ∈ es := by
  induction es generalizing pre with
  | nil => simp [splitExprList] at h
  | cons e' es' ih =>
    unfold splitExprList at h
    split at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, h2, h3⟩ := h
      exact List.mem_cons_of_mem _ (ih (pre := (splitExprList es').1) (Prod.ext rfl (Prod.ext h2 h3)))
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      simp [h.2.1]

/-- `splitExprList` really splits the list: `es = pre ++ e :: post`. -/
theorem splitExprList_eq {es pre post : List RExp} {e : RExp}
    (h : splitExprList es = (pre, some e, post)) : es = pre ++ e :: post := by
  induction es generalizing pre with
  | nil => simp [splitExprList] at h
  | cons e' es' ih =>
    unfold splitExprList at h
    split at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h2, h3⟩ := h
      exact congrArg (e' :: ·) (ih (pre := (splitExprList es').1) (Prod.ext rfl (Prod.ext h2 h3)))
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp

abbrev HoleExp := RExp → RExp

/--
  Local evaluation function
-/
-- TODO: Sind Listen zukunftsfähig? Besonders im Kontext unendliche Traces
-- Niklas Arbeits diesbezüglich sichten
-- Contirnuation Marker bauen
def eval (σ : SymState) (e : RExp) : List ContTr := match e with
  -- val
  | .v _   => []
  -- pv
  | .x y => [(singleton σ, ⟨ .v (σ.find! y).asVal! ⟩) ]
  -- not
  | .not (.v (.b true)) => [(singleton σ, ⟨ .v (.b false) ⟩ )]
  | .not (.v (.b false)) => [(singleton σ, ⟨ .v (.b true) ⟩ )]
  | .not e' => replaceCont (eval σ e') .not
  -- ref s
  | .refS (.x y) => [(singleton σ, ⟨ .v (.refS (Place.pV y) ⟨ "fresh" ⟩) ⟩)]
  | .refS e' => replaceCont (eval σ e') .refS
  -- ref m
  | .refM (.x y) => [(singleton σ, ⟨ .v (.refM (Place.pV y) ⟨ "fresh" ⟩) ⟩)]
  | .refM e' => replaceCont (eval σ e') .refM
  -- addition
  | .op (.v (.z n1)) ROp.add (.v (.z n2)) =>
      if n1 + n2 ≤ 255
        then [(singleton σ, ⟨ .v (.z (n1 + n2)) ⟩ )]
        else [(singleton σ, ⟨ .panic ⟩ )]
  | .op (.v (.z _)) ROp.add (.v _) => panic! "cannot add number and other value"
  | .op (.v (.z n1)) ROp.add e2 => replaceCont (eval σ e2) (.op (.v (.z n1)) ROp.add ·)
  | .op (.v _) ROp.add _ => panic! "cannot only add numbers"
  | .op e1 ROp.add e2 => replaceCont (eval σ e1) (.op · ROp.add e2)
  -- subtraction
  | .op (.v (.z n1)) ROp.sub (.v (.z n2)) =>
      if n1 - n2 ≥ 0
        then [(singleton σ, ⟨ .v (.z (n1 - n2)) ⟩ )]
        else [(singleton σ, ⟨ .panic ⟩ )]
  | .op (.v (.z _)) ROp.sub (.v _) => panic! "cannot subtract number and other value"
  | .op (.v (.z n1)) ROp.sub e2 => replaceCont (eval σ e2) (.op (.v (.z n1)) ROp.sub ·)
  | .op (.v _) ROp.sub _ => panic! "cannot only subtract numbers"
  | .op e1 ROp.sub e2 => replaceCont (eval σ e1) (.op · ROp.sub e2)
  -- multiplication
  | .op (.v (.z n1)) ROp.mul (.v (.z n2)) =>
      if n1 * n2 ≤ 255
        then [(singleton σ, ⟨ .v (.z (n1 * n2)) ⟩ )]
        else [(singleton σ, ⟨ .panic ⟩ )]
  | .op (.v (.z _)) ROp.mul (.v _) => panic! "cannot multiply number and other value"
  | .op (.v (.z n1)) ROp.mul e2 => replaceCont (eval σ e2) (.op (.v (.z n1)) ROp.mul ·)
  | .op (.v _) ROp.mul _ => panic! "cannot only multiply numbers"
  | .op e1 ROp.mul e2 => replaceCont (eval σ e1) (.op · ROp.mul e2)
  -- if then else
  | .ife (.v (.b true)) e2 _ => [(singleton σ, ⟨ e2 ⟩ )]
  | .ife (.v (.b false)) _ e3 => [(singleton σ, ⟨ e3 ⟩ )]
  | .ife (.v _) _ _ => panic! "expected boolean condition"
  | .ife e1 e2 e3 => replaceCont (eval σ e1) (.ife · e2 e3)
  -- assignments
  | .assign (.x y) (.v vl) => [([TraceElem.state σ, TraceElem.state (σ.insert y (.val vl))], ⟨ .unit ⟩)]
  | .assign e1 (.v vl) => replaceCont (eval σ e1) (.assign · (.v vl))
  | .assign e1 e2 => replaceCont (eval σ e2) (.assign e1 ·)
  -- loop
  | .loop _ _ => panic! "loops to be supported"
  -- panic
  | .panic => [([.event σ EventMarker.panicEv σ], ⟨ .v (.tuple []) ⟩)]
  -- tuples and arrays: evaluate the leftmost element that is not yet a value
  | .tuple es => match h : splitExprList es with
    | (pre, some e', post) =>
        have : e' ∈ es := splitExprList_mem h
        replaceCont (eval σ e') (fun x => .tuple (pre ++ [x] ++ post))
    | (_, none, _) => match es.mapM RExp.asValue with
      | some vs => [(singleton σ, ⟨ .v (.tuple vs) ⟩)]
      | none => panic! "unreachable: tuple element is neither a value nor evaluable"
  | .arr es => match h : splitExprList es with
    | (pre, some e', post) =>
        have : e' ∈ es := splitExprList_mem h
        replaceCont (eval σ e') (fun x => .arr (pre ++ [x] ++ post))
    | (_, none, _) => match es.mapM RExp.asValue with
      | some vs => [(singleton σ, ⟨ .v (.arr vs) ⟩)]
      | none => panic! "unreachable: array element is neither a value nor evaluable"
termination_by e

-- Example 3.2
#eval eval (SymState.empty.insert "b" (SVal.val (.b false))) (.x "b")
#eval eval (SymState.empty.insert "b" (SVal.val (.b false))) (.not (.v (.b false)))
#eval eval (SymState.empty.insert "b" (SVal.val (.b false))) (.not (.x "b"))

-- Example 3.3
#eval eval (SymState.empty.insert "arr" (SVal.val (.arr [.z 8, .z 8, .z 8]))) (.refM (.x "arr"))

-- Example 3.4
#eval eval (SymState.empty.insert "b" (SVal.val (.b false))) (.assign (.x "c") (.not (.x "b")))
#eval eval (SymState.empty.insert "b" (SVal.val (.b false))) (.assign (.x "c") (.not (.v (.b false))))
#eval eval (SymState.empty.insert "b" (SVal.val (.b false))) (.assign (.x "c") (.v (.b true)))
