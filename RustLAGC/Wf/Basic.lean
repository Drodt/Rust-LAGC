import RustLAGC.Structures.Rust.Basic
import RustLAGC.Structures.State.Basic
import RustLAGC.Structures.Trace.Basic

@[simp] def containsEv : List EventMarker → EventMarker → Bool
| [], _ => false
| ev :: l, ev' => if ev == ev' then true else containsEv l ev'

@[simp] def wfEv (ev : EventMarker) (sh : SymTrace) : Bool :=
  if ev == EventMarker.panicEv
  then true
  else false

@[simp] def wfBase : SymTrace → Bool
| [] => true
| [.state _] => true
| (.state _) :: sh => (wfBase sh) ∧ ¬(containsEv (SymTrace.events sh) EventMarker.panicEv)
| (.event _ ev _) :: sh => wfBase sh ∧ wfEv ev sh
