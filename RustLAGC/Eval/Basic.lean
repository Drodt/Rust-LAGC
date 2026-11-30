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

/--
  Local evaluation function
-/
-- TODO: Sind Listen zukunftsfähig? Besonders im Kontext unendliche Traces
-- Niklas Arbeits diesbezüglich sichten
-- Contirnuation Marker bauen
def eval (σ : SymState) (e : RExp) : List (SymTrace × ContMarker) := match e with
  | .v a   => []
  | .x y => [(singleton σ, ⟨ .v (σ.find! y).asVal! ⟩) ]
  | .not (.v (.b true)) => [(singleton σ, ⟨ .v (.b false) ⟩ )]
  | .not (.v (.b false)) => [(singleton σ, ⟨ .v (.b true) ⟩ )]
  | .not e' => replaceCont (eval σ e') .not
  | .op (.v (.z n1)) ROp.add (.v (.z n2)) =>
      if n1 + n2 ≤ 255
        then [(singleton σ, ⟨ .v (.z (n1 + n2)) ⟩ )]
        else [(singleton σ, ⟨ .panic ⟩ )]
  | .op (.v (.z n1)) ROp.add (.v _) => panic! "cannot add number and other value"
  | .op (.v (.z n1)) ROp.add e2 => replaceCont (eval σ e2) (.op (.v (.z n1)) ROp.add ·)
  | .op (.v _) ROp.add e2 => panic! "cannot only add numbers"
  | .op e1 ROp.add e2 => replaceCont (eval σ e1) (.op · ROp.add e2)
  -- same for other operators / different types
  | .ife (.v (.b true)) e2 e3 => [(singleton σ, ⟨ e2 ⟩ )]
  | .ife (.v (.b false)) e2 e3 => [(singleton σ, ⟨ e3 ⟩ )]
  | .ife (.v _) e2 e3 => panic! "expected boolean condition"
  | .ife e1 e2 e3 => replaceCont (eval σ e1) (.ife · e2 e3)
  -- loop
  | .panic => [([.event σ EventMarker.panicEv σ], ⟨ .v (.tuple []) ⟩)]
  | _ => sorry
