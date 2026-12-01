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

def replaceCont (T : List (SymTrace × ContMarker)) (m : RExp → RExp) : List (SymTrace × ContMarker) :=
  T.map (fun (τ, ⟨e⟩) => (τ, ⟨ m e ⟩))

def splitExprList (es : List RExp) : (List RExp × (Option RExp) × List RExp) := match es with
| [] => ([], none, [])
| e :: es' =>
    if e.isValue
      then ([], some e, es')
      else (e :: (splitExprList es').1, (splitExprList es').2.1, (splitExprList es').2.2)

/--
  Local evaluation function
-/
-- TODO: Sind Listen zukunftsfähig? Besonders im Kontext unendliche Traces
-- Niklas Arbeits diesbezüglich sichten
-- Contirnuation Marker bauen
def eval (σ : SymState) (e : RExp) : List (SymTrace × ContMarker) := match e with
  -- val
  | .v a   => []
  -- pv
  | .x y => [(singleton σ, ⟨ .v (σ.find! y).asVal! ⟩) ]
  -- not
  | .not (.v (.b true)) => [(singleton σ, ⟨ .v (.b false) ⟩ )]
  | .not (.v (.b false)) => [(singleton σ, ⟨ .v (.b true) ⟩ )]
  | .not e' => replaceCont (eval σ e') .not
  -- addition
  | .op (.v (.z n1)) ROp.add (.v (.z n2)) =>
      if n1 + n2 ≤ 255
        then [(singleton σ, ⟨ .v (.z (n1 + n2)) ⟩ )]
        else [(singleton σ, ⟨ .panic ⟩ )]
  | .op (.v (.z n1)) ROp.add (.v _) => panic! "cannot add number and other value"
  | .op (.v (.z n1)) ROp.add e2 => replaceCont (eval σ e2) (.op (.v (.z n1)) ROp.add ·)
  | .op (.v _) ROp.add e2 => panic! "cannot only add numbers"
  | .op e1 ROp.add e2 => replaceCont (eval σ e1) (.op · ROp.add e2)
  -- subtraction
  | .op (.v (.z n1)) ROp.sub (.v (.z n2)) =>
      if n1 - n2 ≥ 0
        then [(singleton σ, ⟨ .v (.z (n1 - n2)) ⟩ )]
        else [(singleton σ, ⟨ .panic ⟩ )]
  | .op (.v (.z n1)) ROp.sub (.v _) => panic! "cannot subtract number and other value"
  | .op (.v (.z n1)) ROp.sub e2 => replaceCont (eval σ e2) (.op (.v (.z n1)) ROp.sub ·)
  | .op (.v _) ROp.sub e2 => panic! "cannot only subtract numbers"
  | .op e1 ROp.sub e2 => replaceCont (eval σ e1) (.op · ROp.sub e2)
  -- multiplication
  | .op (.v (.z n1)) ROp.mul (.v (.z n2)) =>
      if n1 * n2 ≤ 255
        then [(singleton σ, ⟨ .v (.z (n1 * n2)) ⟩ )]
        else [(singleton σ, ⟨ .panic ⟩ )]
  | .op (.v (.z n1)) ROp.mul (.v _) => panic! "cannot multiply number and other value"
  | .op (.v (.z n1)) ROp.mul e2 => replaceCont (eval σ e2) (.op (.v (.z n1)) ROp.mul ·)
  | .op (.v _) ROp.mul e2 => panic! "cannot only multiply numbers"
  | .op e1 ROp.mul e2 => replaceCont (eval σ e1) (.op · ROp.mul e2)
  -- if then else
  | .ife (.v (.b true)) e2 e3 => [(singleton σ, ⟨ e2 ⟩ )]
  | .ife (.v (.b false)) e2 e3 => [(singleton σ, ⟨ e3 ⟩ )]
  | .ife (.v _) e2 e3 => panic! "expected boolean condition"
  | .ife e1 e2 e3 => replaceCont (eval σ e1) (.ife · e2 e3)
  -- loop
  | .loop lbl body => panic! "loops to be supported"
  -- panic
  | .panic => [([.event σ EventMarker.panicEv σ], ⟨ .v (.tuple []) ⟩)]
  | .tuple es => replaceCont (eval σ (splitExprList es).2.1.get!)
        (fun x => (.tuple ((splitExprList es).1 ++ [x] ++ (splitExprList es).2.2)))
  | _ => sorry
