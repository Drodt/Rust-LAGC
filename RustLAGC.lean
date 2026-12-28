-- This module serves as the root of the `RustLAGC` library. Import modules here that should be built as part of the library.
-- import RustLAGC.While

import RustLAGC.Structures.Rust.Basic
import RustLAGC.Structures.Rust.Lemmas
import RustLAGC.Structures.Value.Basic
import RustLAGC.Structures.Value.Lemmas
import RustLAGC.Structures.State.Basic
import RustLAGC.Structures.State.Lemmas
import RustLAGC.Structures.Trace.Basic
import RustLAGC.Structures.Trace.Lemmas
import RustLAGC.Eval.Basic
import RustLAGC.Eval.Old
import RustLAGC.Eval.Lemmas
import RustLAGC.Wf.Basic
import RustLAGC.Compose.Basic
import RustLAGC.Compose.Lemmas
import RustLAGC.Compose.Determinism

open SVal
open SymState
open SymTrace

#eval (updateVar SymState.empty "x" (val (Val.z 2))).toList
#eval (updateVar ⟨[("z", sym), ("x", (val (Val.z 2)))].toAssocList, by decide⟩ "z" (val (Val.z 2))).toList
#eval symb ⟨[("x", sym), ("y", (val (Val.b true)))].toAssocList, by decide⟩

#check ε
#check ε ++ [TraceElem.state ⟨[("x", sym), ("y", val (Val.b true))].toAssocList, by decide⟩]
