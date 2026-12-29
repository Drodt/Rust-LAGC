import RustLAGC.Structures.Rust.Basic
import RustLAGC.Structures.State.Basic
import RustLAGC.Structures.Trace.Basic

@[simp]
def containsEv : List EventMarker → EventMarker → Bool
  | [], _ => false
  | ev :: l, ev' => if ev == ev' then true else containsEv l ev'

@[simp]
def containsInvEvWithCId : List EventMarker → CId → Bool
  | [], _ => false
  | .invEv _ i' _ :: evs, i => if i == i' then true else containsInvEvWithCId evs i
  | _ :: evs, i => containsInvEvWithCId evs i

/--
  Eqs. (46)-(49): may `ev` directly follow the trace `sh`? As `wfBase` works on reversed traces, `sh` is
  in reverse order (latest element first), so the paper's `lastEv(sh)` is `sh.events.head?`.
-/
@[simp]
def wfEv (ev : EventMarker) (sh : SymTrace) : Bool :=
  match ev with
  | .panicEv => true
  | .invEv _ i _ => ¬ containsInvEvWithCId sh.events i
  | .invREv foo i eps =>
      sh.events.head?
      == some
          (.invEv foo i
            (eps.mapM
              (fun x =>
                match x with
                | EvPar.var _ => none
                | .val v => some v)).get!)
  | .retEv _ => true
  | .compREv _ ep =>
      sh.events.head?
      == some
          (.retEv
            (match ep with
              | .var _ => none
              | .val v => some v).get!)

/--
  `wf` on reversed traces. As in the paper, states do not influence the well-formedness: after a panic,
  rule `Step.panic` still drops the variables of the open blocks. But no event may follow a panic.
-/
@[simp]
def wfBase : SymTrace → Bool
  | [] => true
  | (.state _) :: sh => wfBase sh
  | (.event _ ev _) :: sh =>
      wfBase sh ∧ wfEv ev sh ∧ ¬(containsEv (SymTrace.events sh) EventMarker.panicEv)

@[simp] def wf (τ : SymTrace) : Bool := τ.isConcrete ∧ wfBase τ.reverse

section Examples

-- Example 3.9
private abbrev σ0 := SymState.empty
private abbrev cid0 : CId := ⟨0⟩

private abbrev τ0 : SymTrace :=
  [.event σ0 (EventMarker.panicEv) σ0, .event σ0 (EventMarker.invEv "foo" cid0 [.z 3]) σ0]

example : ¬wf τ0 := by decide

-- A state may follow a panic, an event must not
example : wf [.event σ0 .panicEv σ0, .state σ0] := by decide

example : ¬wf [.event σ0 .panicEv σ0, .state σ0, .event σ0 (.retEv (.z 3)) σ0] := by
  decide

private abbrev τ1 : SymTrace :=
  [
    .event σ0 (EventMarker.invEv "foo" cid0 [.z 3]) σ0,
    .event σ0 (EventMarker.invREv "foo" cid0 [.val (.z 3)]) σ0
  ]

example : wf τ1 := by decide

-- As in the paper, with the state after the reaction extended by `x`
example
    : wf
        [
          .state σ0,
          .event σ0 (.invEv "foo" cid0 [.z 3]) σ0,
          .event σ0 (.invREv "foo" cid0 [.val (.z 3)]) (σ0.insert "x" (.val (.z 3)))
        ] := by decide

-- An event must not drop variables
example : ¬wf [.event (σ0.insert "x" (.val (.z 3))) (.retEv (.z 3)) σ0] := by decide

-- The invocation may follow a plain state
example : wf (.state σ0 :: τ1) := by decide

-- The *latest* event counts: a second call after a completed first one
private abbrev cid1 : CId := ⟨1⟩

private abbrev τ2 : SymTrace :=
  τ1
  ++ [
    .event σ0 (.retEv (.z 6)) σ0,
    .event σ0 (.compREv cid0 (.val (.z 6))) σ0,
    .event σ0 (.invEv "foo" cid1 [.z 4]) σ0,
    .state σ0,
    .event σ0 (.invREv "foo" cid1 [.val (.z 4)]) σ0
  ]

example : wf τ2 := by decide

-- ... and the reaction must match it, not an earlier invocation
example : ¬wf (τ2 ++ [.event σ0 (.invREv "foo" cid0 [.val (.z 3)]) σ0]) := by decide
