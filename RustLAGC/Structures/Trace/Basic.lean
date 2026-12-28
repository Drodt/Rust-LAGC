/-
  Work Package A2

  Based on section 2
-/

import Std
import RustLAGC.Data.AssocList
import RustLAGC.Structures.Value.Basic
import RustLAGC.Structures.Value.Lemmas
import RustLAGC.Structures.State.Basic
import RustLAGC.Structures.State.Lemmas
import RustLAGC.Structures.Rust.Basic

open Std
open Lean
open SVal

/--
  Def. 2.4. Inductive type of event parameters
-/
inductive EvPar where
  | var : LVar → EvPar
  | val : Val → EvPar

deriving instance BEq for EvPar

instance : Repr EvPar where
  reprPrec p _ :=
    match p with
    | .var x => repr x
    | .val v => repr v

/--
  Def. 2.4. Inductive type of event markers
-/
inductive EventMarker where
  | panicEv : EventMarker
  | invEv : String → CId → List Val → EventMarker
  | invREv : String → CId → List EvPar → EventMarker
  | retEv : Val → EventMarker
  | compREv : CId → EvPar → EventMarker
deriving Inhabited

@[simp]
def EventMarker.invREvC (foo : String) (i : CId) (args : List Val) :=
  EventMarker.invREv foo i (args.map .val)

@[simp]
def EventMarker.invREvX (foo : String) (i : CId) (args : List LVar) :=
  EventMarker.invREv foo i (args.map .var)

@[simp] def EventMarker.compREvC (i : CId) (v : Val) := EventMarker.compREv i (.val v)

@[simp] def EventMarker.compREvX (i : CId) (X : LVar) := EventMarker.compREv i (.var X)

@[simp]
def EventMarker.vars (ev : EventMarker) : List LVar :=
  match ev with
  | .panicEv | .invEv _ _ _ | retEv _ => []
  | .invREv _ _ eps =>
      eps.filterMap
        (fun ep =>
          match ep with
          | EvPar.var x => some x
          | _ => none)
  | .compREv _ ep =>
      match ep with
      | EvPar.var x => [x]
      | _ => []

instance : Repr EventMarker where
  reprPrec ev _ :=
    match ev with
    | .panicEv => "panicEv()"
    | .invEv foo i eps =>
        "invEv" ++ Format.paren (Format.joinSep ([repr foo, repr i] ++ eps.map repr) ", ")
    | .invREv foo i eps =>
        "invREv"
        ++ Format.paren (Format.joinSep ([repr foo, repr i] ++ eps.map repr) ", ")
    | .retEv v => "retEv" ++ Format.paren (repr v)
    | .compREv i ep => "compREv" ++ Format.paren (Format.joinSep ([repr i, repr ep]) ", ")

deriving instance BEq for EventMarker

@[simp]
def EvPar.rename : EvPar → Renaming → EvPar
  | .var x, r => .var (r.var x)
  | .val v, r => .val (v.rename r)

@[simp]
def EventMarker.rename : EventMarker → Renaming → EventMarker
  | .panicEv, _ => .panicEv
  | .invEv foo i vs, r => .invEv foo (r.call i) (vs.map (·.rename r))
  | .invREv foo i eps, r => .invREv foo (r.call i) (eps.map (·.rename r))
  | .retEv v, r => .retEv (v.rename r)
  | .compREv i ep, r => .compREv (r.call i) (ep.rename r)

/--
  Equality of events modulo a renaming that keeps the variables `xs`. The renaming `κ` of the call
  identifiers is given, because it must be the same for all events of a trace: `invEv(foo, i, v)` and
  its reaction have to stay related. Variables and borrow identifiers can be reused later in a trace,
  so their renaming is chosen for each event.
-/
def EventMarker.eqModR (ev1 ev2 : EventMarker) (xs : List LVar) (κ : CId → CId) : Prop :=
  ∃ r : Renaming, r.bijective ∧ r.call = κ ∧ (∀ x ∈ xs, r.var x = x) ∧ ev2 = ev1.rename r

-- Def. 2.4.
inductive TraceElem where
  | state : SymState → TraceElem
  -- represent σ ↷ ev ↷ σ' (the second is σ')
  | event : SymState → EventMarker → SymState → TraceElem

deriving instance BEq for _root_.TraceElem
deriving instance Inhabited for _root_.TraceElem

instance : Repr _root_.TraceElem where
  reprPrec te _ :=
    match te with
    | .state σ => repr σ
    | .event σ1 ev σ2 => repr σ1 ++ " ↷ " ++ repr ev ++ " ↷ " ++ repr σ2

@[simp]
def TraceElem.isState : _root_.TraceElem -> Bool
  | TraceElem.state _ => true
  | _ => false

@[simp]
def TraceElem.isEvent : _root_.TraceElem -> Bool
  | TraceElem.event _ _ _=> true
  | _ => false

/--
  Def. 2.4. Construction of symbolic traces
-/
abbrev SymTrace := List _root_.TraceElem

def ε : SymTrace := List.nil

open EventMarker

/--
  Singleton trace
-/
@[simp]
def SymTrace.singleton (s : SymState) : SymTrace := [TraceElem.state s]

@[simp]
def SymTrace.retEv (σ : SymState) (v : Val) : SymTrace :=
  [.event σ (EventMarker.retEv v) σ]

@[simp]
def SymTrace.invREvX (σ : SymState) (foo : String) (i : CId) (args : List RVar)
    : SymTrace :=
  [.event σ (EventMarker.invREvX foo i args) (σ.introSymVars args)]

@[simp]
def SymTrace.compREvX (σ : SymState) (i : CId) (X : LVar) : SymTrace :=
  [.event σ (EventMarker.compREvX i X) (σ.updateVar X .sym)]

@[simp]
def SymTrace.last? (τ : SymTrace) : Option SymState :=
  match τ.getLast? with
  | some (.state σ) => some σ
  | some (.event _ _ σ) => some σ
  | none => none

@[simp] def SymTrace.last! (τ : SymTrace) : SymState := τ.last?.get!

@[simp]
def SymTrace.lastEv? (τ : SymTrace) : Option EventMarker :=
  match τ with
  | [] => none
  | [.event _ ev _] => some ev
  | _ :: τ' => SymTrace.lastEv? τ'

@[simp] def SymTrace.lastEv! (τ : SymTrace) : EventMarker := τ.lastEv?.get!

/-
  Symbolic chop; stitching together two traces
-/
def chop (a b : SymTrace) : Option SymTrace :=
  match a.getLast?, b with
  | some (.state σ), .state σ' :: τ2 => if σ == σ' then some (a ++ τ2) else none
  | some (.event _ _ σ), .state σ' :: τ2 => if σ == σ' then some (a ++ τ2) else none
  | some (.state σ), .event σ' _ _ :: _ =>
      if σ == σ' then some (a.dropLast ++ b) else none
  | some (.event _ _ σ), .event σ' _ _ :: _ => if σ == σ' then some (a ++ b) else none
  | _, _ => none

/-
  Concretization Mapping
-/
-- def concrete (x : Var) : SVal := sorry

-- Trace Concretization
-- def concrete (x : Var) : SVal := sorry
-- TODO: Values zu Expression abbilden per Funktion oder Typsystem
structure ContMarker where
  expr : RExp

instance : Repr ContMarker where
  reprPrec c _ := "K(" ++ repr c.expr ++ ")"

-- Property on 1:3
-- Trace compostion ensures that all generated traces have a state on either side of each event marker

-- Well-Formed and Shining Trace - Definition 2.2
inductive varSym : Prop
  | s

inductive evSym : Prop
inductive exten : Prop

-- Example 2.5 (We fix the kind of event markers above, so we use `compREv` for `ev_0` here)
private def σ0: SymState :=
  ⟨[("X", sym), ("y", val (Val.b false))].toAssocList, by decide⟩
#eval [TraceElem.event σ0 (.compREv ⟨0⟩ (.var "X")) (σ0.updateVar "y" (val (Val.b true)))]

-- Other examples
-- Empty trace
#check ε

/--
  Def. 2.6. Concretization mapping: a list of mappings Var → Val without duplicate keys
-/
structure ConcrMap where
  list : _root_.AssocList LVar Val
  noDups : list.noDups

namespace ConcrMap

instance : Repr ConcrMap where
  reprPrec ρ n := reprPrec ρ.list.toList n

@[simp] def toList (ρ : ConcrMap) := ρ.list.toList

@[simp] def find? (ρ : ConcrMap) (x : LVar) : Option Val := ρ.list.find? x

@[simp] def contains (ρ : ConcrMap) (x : LVar) : Bool := ρ.list.contains x

@[simp] def dom (ρ : ConcrMap) : List LVar := ρ.toList.map fun x => x.fst

-- Def. 2.6.
@[simp]
def isFor (ρ : ConcrMap) (σ : SymState) : Bool :=
  σ.symb.all (fun X => ρ.contains X)
  /\ σ.dom.all (fun x => ρ.contains x == (σ.find? x == some SVal.sym))

@[simp]
def toState (ρ : ConcrMap) : SymState :=
  ⟨ρ.list.mapVal (fun _ v => (SVal.val v)), ρ.list.mapVal_preserves_noDups _ ρ.noDups⟩

theorem applyOnState_noDups (ρ : ConcrMap) (σ : SymState)
    : (ρ.toState.toList
        ++ (σ.toList.filter (fun (x, _) => ¬ρ.contains x))).toAssocList.noDups := by
  have hρ := (AssocList.noDups_iff_nodup _).mp ρ.noDups
  have hσ := (AssocList.noDups_iff_nodup _).mp σ.noDups
  rw [AssocList.noDups_iff_nodup, List.toList_toAssocList, List.map_append,
    List.nodup_append]
  refine ⟨
    by simpa [List.map_map, Function.comp_def] using hρ,
    (List.filter_sublist.map _).nodup hσ,
    ?_
  ⟩
  simp [AssocList.contains_eq]
  rintro a v hv _ w hw hn rfl
  refine of_decide_eq_true hn ?_
  simpa [AssocList.contains_eq] using ⟨v, hv⟩

-- Def. 2.6.
@[simp]
def applyOnState (ρ : ConcrMap) (σ : SymState) : SymState :=
  ⟨
    (ρ.toState.toList ++ (σ.toList.filter (fun (x, _) => ¬ρ.contains x))).toAssocList,
    applyOnState_noDups ρ σ
  ⟩

private def ρ0 : ConcrMap := ⟨[("X", Val.z 3)].toAssocList, by decide⟩
#eval applyOnState ρ0 σ0

@[simp]
def applyOnEvPar (ρ : ConcrMap) (ep : EvPar) : EvPar :=
  match ep with
  | .val v => .val v
  | .var x =>
      match ρ.find? x with
      | some v => .val v
      | none => .var x

-- Def. 2.8.
@[simp]
def applyOnEvent (ρ : ConcrMap) (ev : EventMarker) : EventMarker :=
  match ev with
  | .invREv foo i eps => .invREv foo i (eps.map ρ.applyOnEvPar)
  | .compREv i ep => .compREv i (ρ.applyOnEvPar ep)
  | ev => ev

-- Def. 2.8.
@[simp]
def applyOnTraceElem (ρ : ConcrMap) (te : _root_.TraceElem) : _root_.TraceElem :=
  match te with
  | TraceElem.state σ => TraceElem.state (ConcrMap.applyOnState ρ σ)
  | TraceElem.event σ1 ev σ2 =>
      TraceElem.event (ρ.applyOnState σ1) (ρ.applyOnEvent ev) (ρ.applyOnState σ2)

-- Def. 2.8.
@[simp]
def applyOnTrace (ρ : ConcrMap) (τ : SymTrace) : SymTrace :=
  τ.map (fun te => ρ.applyOnTraceElem te)

end ConcrMap

namespace SymTrace

@[simp]
def states (τ : SymTrace) : List SymState :=
  match τ with
  | [] => []
  | TraceElem.state σ :: τ' => σ :: (states τ')
  | TraceElem.event σ1 _ σ2 :: τ' => [σ1, σ2] ++ (states τ')

@[simp]
def events (τ : SymTrace) : List EventMarker :=
  τ.filterMap
    (fun te =>
      match te with
      | TraceElem.event _ ev _ => some ev
      | _ => none)

-- Def. 2.10 (S)
@[simp]
def symb (τ : SymTrace) : List LVar :=
  τ.states.foldl (fun s σ => s ++ σ.symb) []

-- Def. 2.10 (Eq. (3))
@[simp]
def eventsSurroundedByFittingStates (τ : SymTrace) : Bool :=
  match τ with
  | TraceElem.state _ :: τ' => eventsSurroundedByFittingStates τ'
  | TraceElem.event σ1 _ σ2 :: τ' => σ2.extends σ1 ∧ eventsSurroundedByFittingStates τ'
  | [] => true

-- Def. 2.10.
@[simp]
def wellFormed (τ : SymTrace) : Bool :=
  τ.states.all (fun σ => σ.dom.all (fun x => σ.symb.contains x || ¬τ.symb.contains x))
  ∧ τ.events.all (fun ev => ev.vars.all (fun x => τ.symb.contains x))
  ∧ τ.eventsSurroundedByFittingStates

-- Def. 2.10.
@[simp]
def isConcrete (τ : SymTrace) : Bool :=
  τ.wellFormed ∧ τ.symb.isEmpty

theorem symb_eq_flatMap (τ : SymTrace) : τ.symb = τ.states.flatMap SymState.symb := by
  simp only [symb]
  generalize τ.states = l
  suffices ∀ init, l.foldl (fun s σ => s ++ σ.symb) init = init ++ l.flatMap SymState.symb by
    simpa using this []
  induction l with
  | nil => simp
  | cons σ l ih => intro init; rw [List.foldl_cons, ih]; simp

/-- The tail of a concrete trace is concrete. -/
theorem isConcrete_cons (te : _root_.TraceElem) (τ : SymTrace) (h : isConcrete (te :: τ))
    : τ.isConcrete := by
  have hs : ∀ τ : SymTrace, τ.symb = [] ↔ ∀ σ ∈ τ.states, σ.symb = [] := by
    intro τ; simp [symb_eq_flatMap, -symb, -states]
  simp only [isConcrete, wellFormed, Bool.decide_and, Bool.and_eq_true,
    decide_eq_true_eq, List.isEmpty_iff] at h ⊢
  obtain ⟨⟨_, hev, hsur⟩, hsym⟩ := h
  have hsymτ : τ.symb = [] := by
    rw [hs] at hsym ⊢
    intro σ hσ
    apply hsym
    cases te <;> simp [hσ]
  refine ⟨⟨?_, ?_, ?_⟩, hsymτ⟩
  · simp [hsymτ, -symb]
  · rw [hsym] at hev
    rw [hsymτ]
    simp only [List.all_eq_true] at hev ⊢
    intro ev hev'
    apply hev ev
    obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp hev'
    exact List.mem_filterMap.mpr ⟨a, List.mem_cons_of_mem _ ha, h⟩
  · cases te with
    | state σ => simpa only [eventsSurroundedByFittingStates] using hsur
    | event σ1 ev σ2 =>
        simp only [eventsSurroundedByFittingStates, decide_eq_true_eq] at hsur
        exact hsur.2

/--
  Equality of two traces modulo renaming, for a fixed renaming `κ` of the call identifiers. The other
  names may be renamed differently in every state and event, as in Def. 3.20.
-/
@[simp]
def eqModRWith (κ : CId → CId) (τ1 τ2 : SymTrace) (concr1 : τ1.isConcrete)
    (concr2 : τ2.isConcrete) (xs : List LVar)
    : Prop :=
  match τ1, τ2, concr1, concr2 with
  | [], [], _, _ => True
  | TraceElem.state σ1 :: τ1', TraceElem.state σ2 :: τ2', c1, c2 =>
      σ1.eqModR σ2 xs
      ∧ eqModRWith κ τ1' τ2' (isConcrete_cons _ _ c1) (isConcrete_cons _ _ c2) xs
  | TraceElem.event σ11 ev1 σ12 :: τ1', TraceElem.event σ21 ev2 σ22 :: τ2', c1, c2 =>
      ev1.eqModR ev2 xs κ
      ∧ σ11.eqModR σ21 xs
      ∧ σ12.eqModR σ22 xs
      ∧ eqModRWith κ τ1' τ2' (isConcrete_cons _ _ c1) (isConcrete_cons _ _ c2) xs
  | _, _, _, _ => False

-- Def 3.22, except that events are equal modulo renaming instead of equal
def eqModR (τ1 τ2 : SymTrace) (concr1 : τ1.isConcrete) (concr2 : τ2.isConcrete)
    (xs : List LVar)
    : Prop :=
  ∃ r : Renaming, r.bijective ∧ eqModRWith r.call τ1 τ2 concr1 concr2 xs

end SymTrace

@[simp]
def ConcrMap.isForTr (ρ : ConcrMap) (τ : SymTrace) : Bool :=
  τ.states.all ρ.isFor

-- Example 2.9 (same alteration as for example 2.8)
private abbrev τ0 : SymTrace :=
  [.event σ0 (.compREv ⟨0⟩ (.var "X")) (σ0.updateVar "y" (val (Val.b true)))]
#eval τ0
example : ¬τ0.isConcrete := by decide
private def ρ0 : ConcrMap := ⟨[("X", Val.z 3)].toAssocList, by decide⟩
#eval ConcrMap.applyOnTrace ρ0 τ0
