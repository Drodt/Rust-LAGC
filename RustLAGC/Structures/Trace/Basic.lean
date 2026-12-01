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
  reprPrec p _ := match p with
  | .var x => repr x
  | .val v => repr v

/--
  Def. 2.4. Inductive type of event markers
-/
structure EventMarker where
  name : String
  params : List EvPar

@[simp] def EventMarker.panicEv := EventMarker.mk "panicEv" []

@[simp] def EventMarker.vars (ev : EventMarker) : List LVar := match ev with
| mk _ eps => eps.filterMap (fun ep => match ep with
  | EvPar.var x => some x
  | _ => none
)

instance : Repr EventMarker where
  reprPrec ev _ := ev.name ++ repr ev.params

deriving instance BEq for EventMarker

-- Def. 2.4.
inductive TraceElem where
| state : SymState → TraceElem
| event : SymState → EventMarker → SymState → TraceElem

deriving instance BEq for _root_.TraceElem
deriving instance Inhabited for _root_.TraceElem

instance : Repr _root_.TraceElem where
  reprPrec te _ := match te with
  | .state σ => repr σ
  | .event σ1 ev σ2 => repr σ1 ++ " ↷ " ++ repr ev ++ repr σ2

@[simp] def TraceElem.isState : _root_.TraceElem -> Bool
| TraceElem.state _ => true
| _ => false

@[simp] def TraceElem.isEvent : _root_.TraceElem -> Bool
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
def SymTrace.singleton (s : SymState) : SymTrace := [ TraceElem.state s ]

/-
  Symbolic chop; stitching together two traces
-/
def chop (a b : SymTrace) : Option SymTrace := match a, b with
| [] , _ => none
| _, [] => none
| τ1, σ :: τ2 => if τ1.getLast! == σ then some (τ1 ++ τ2) else none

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
inductive evSym  : Prop
inductive exten  : Prop

-- Example 2.3
def σ₀: SymState := ⟨[("X", sym), ("y", val (Val.b false))].toAssocList, by decide⟩
#check [TraceElem.event (σ₀.updateVar "y" (val (Val.b true))) ⟨"ev₀", [EvPar.var "X"]⟩ σ₀]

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
@[simp] def isFor (ρ : ConcrMap) (σ : SymState) : Bool :=
  σ.symb.all (fun X => ρ.contains X)
  /\ σ.dom.all (fun x => ρ.contains x == (σ.find? x == some SVal.sym))

@[simp] def toState (ρ : ConcrMap) : SymState :=
  ⟨ρ.list.mapVal (fun _ v => (SVal.val v)), ρ.list.mapVal_preserves_noDups _ ρ.noDups⟩

theorem applyOnState_noDups (ρ : ConcrMap) (σ : SymState) :
    (ρ.toState.toList ++ (σ.toList.filter (fun (x, _) => ¬ρ.contains x))).toAssocList.noDups := by
  have hρ := (AssocList.noDups_iff_nodup _).mp ρ.noDups
  have hσ := (AssocList.noDups_iff_nodup _).mp σ.noDups
  rw [AssocList.noDups_iff_nodup, List.toList_toAssocList, List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def] using hρ
  · exact (List.filter_sublist.map _).nodup hσ
  · intro a ha b hb hab
    subst hab
    simp only [toState, SymState.toList, AssocList.toList_mapVal, List.map_map, List.mem_map,
      Function.comp_apply, List.mem_filter] at ha hb
    obtain ⟨⟨k, v⟩, hk, rfl⟩ := ha
    obtain ⟨⟨k', v'⟩, ⟨_, hnc⟩, hk'⟩ := hb
    simp only at hk' hnc
    subst hk'
    simp [AssocList.contains_eq] at hnc
    exact hnc _ v hk rfl

-- Def. 2.6.
@[simp] def applyOnState (ρ : ConcrMap) (σ : SymState) : SymState :=
  ⟨(ρ.toState.toList ++ (σ.toList.filter (fun (x, _) => ¬ρ.contains x))).toAssocList,
    applyOnState_noDups ρ σ⟩

def ρ₀ : ConcrMap := ⟨[("X", Val.z 3)].toAssocList, by decide⟩
#eval applyOnState ρ₀ σ₀

-- Def. 2.8.
@[simp] def applyOnEvent (ρ : ConcrMap) (ev : EventMarker) : EventMarker :=
  (.mk ev.1
      (ev.2.map (fun e => match e with
        | EvPar.var x => if let some v := ρ.find? x
            then EvPar.val v
            else e
        | EvPar.val _ => e
        )))

-- Def. 2.8.
@[simp] def applyOnTraceElem (ρ : ConcrMap) (te : _root_.TraceElem) : _root_.TraceElem := match te with
| TraceElem.state σ => TraceElem.state (ConcrMap.applyOnState ρ σ)
| TraceElem.event σ1 ev σ2 => TraceElem.event (ρ.applyOnState σ1) (ρ.applyOnEvent ev) (ρ.applyOnState σ2)

-- Def. 2.8.
@[simp] def applyOnTrace (ρ : ConcrMap) (τ : SymTrace) : SymTrace :=
  τ.map (fun te => ρ.applyOnTraceElem te)

end ConcrMap

namespace SymTrace

@[simp] def states (τ : SymTrace) : List SymState :=
  match τ with
  | [] => []
  | TraceElem.state σ :: τ' => σ :: (states τ')
  | TraceElem.event σ1 _ σ2 :: τ' => [σ1, σ2] ++ (states τ')

@[simp] def events (τ : SymTrace) : List EventMarker :=
  τ.filterMap (fun te => match te with
  | TraceElem.event _ ev _ => some ev
  | _ => none)

-- Def. 2.10 (S)
@[simp] def symb (τ : SymTrace) : List LVar :=
  τ.states.foldl (fun s σ => s ++ σ.symb) []

-- Def. 2.10 (Eq. (3))
@[simp] def eventsSurroundedByFittingStates (τ : SymTrace) : Bool := match τ with
| TraceElem.state _ :: τ' => eventsSurroundedByFittingStates τ'
| TraceElem.event σ1 _ σ2 :: τ' => σ2.extends σ1 ∧ eventsSurroundedByFittingStates τ'
| [] => true

-- Def. 2.10.
@[simp] def wellFormed (τ : SymTrace) : Bool :=
  τ.states.all (fun σ => σ.dom.all (fun x => σ.symb.contains x || ¬τ.symb.contains x))
  ∧ τ.events.all (fun ev => ev.vars.all (fun x => τ.symb.contains x))
  ∧ τ.eventsSurroundedByFittingStates

-- Def. 2.10.
@[simp] def isConcrete (τ : SymTrace) : Bool :=
  τ.wellFormed ∧ τ.symb.isEmpty

end SymTrace

@[simp] def ConcrMap.isForTr (ρ : ConcrMap) (τ : SymTrace) : Bool :=
  τ.states.all ρ.isFor
