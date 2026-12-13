import RustLAGC.Structures.Rust.Basic
import RustLAGC.Structures.State.Basic
import RustLAGC.Structures.Trace.Basic

@[simp] def containsEv : List EventMarker → EventMarker → Bool
| [], _ => false
| ev :: l, ev' => if ev == ev' then true else containsEv l ev'

@[simp] def containsInvEvWithCId : List EventMarker → CId → Bool
| [], _ => false
| .invEv _ i' _ :: evs, i => if i == i' then true else containsInvEvWithCId evs i
| _ :: evs, i => containsInvEvWithCId evs i

@[simp] def wfEv (ev : EventMarker) (sh : SymTrace) : Bool :=
match ev with
| .panicEv => true
| .invEv _ i _ => ¬ containsInvEvWithCId sh.events i
| .invREv foo i eps =>
    sh.lastEv? == some (.invEv foo i (eps.mapM (fun x => match x with
    | EvPar.var _ => none
    | .val v => some v)).get!)
| .retEv _ => true
| .compREv _ ep =>
    sh.lastEv? == some (.retEv (match ep with
    | .var _ => none
    | .val v => some v).get!)


@[simp] def wfBase : SymTrace → Bool
| [] => true
| [.state _] => true
| (.state _) :: sh => (wfBase sh) ∧ ¬(containsEv (SymTrace.events sh) EventMarker.panicEv)
| (.event _ ev _) :: sh => wfBase sh ∧ wfEv ev sh ∧ ¬(containsEv (SymTrace.events sh) EventMarker.panicEv)

@[simp] def wf (τ : SymTrace) : Bool := τ.isConcrete ∧ wfBase τ.reverse

section Examples

-- Example 3.9
private abbrev σ0 := SymState.empty
private abbrev cid0 : CId := ⟨0⟩
private abbrev τ0 : SymTrace := [.event σ0 (EventMarker.panicEv) σ0, .event σ0 (EventMarker.invEv "foo" cid0 [.z 3]) σ0]

example : ¬wf τ0 := by decide

private abbrev τ1 : SymTrace := [.event σ0 (EventMarker.invEv "foo" cid0 [.z 3]) σ0, .event σ0 (EventMarker.invREv "foo" cid0 [.val (.z 3)]) σ0]
example : wf τ1 := by decide
