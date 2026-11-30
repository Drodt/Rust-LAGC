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

/--
  Local evaluation function
-/
-- TODO: Sind Listen zukunftsfähig? Besonders im Kontext unendliche Traces
-- Niklas Arbeits diesbezüglich sichten
-- Contirnuation Marker bauen
def eval (σ : SymState) (e : RExp) : List SymTrace × ContMarker := match e with
  | .v a   => ([ singleton σ ], ⟨ .v a ⟩)
  | .not a => ([ singleton σ ], ⟨ .v <| .b false ⟩)
  | _ => sorry
