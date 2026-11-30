import RustLAGC.Structures.Trace.Basic

theorem ConcrMap.find_no_dups (ρ : ConcrMap) (x : LVar) (v : Val) : (ρ.find? x = some v) ↔ ((x, v) ∈ ρ.toList) := by
  simp only [ConcrMap.find?, ConcrMap.toList]
  exact ρ.list.find?_eq_some_iff_mem ρ.noDups x v

theorem ConcrMap.list_find_noDups (ρ : ConcrMap) (x : LVar) (v : Val) : (ρ.toList.find? (fun y => y.fst == x) = some (x, v)) ↔ ((x, v) ∈ ρ.toList) := by
  rw [← ConcrMap.find_no_dups]
  simp only [ConcrMap.find?, ConcrMap.toList, AssocList.find?_eq]
  constructor
  · intro h
    simp [h]
  · intro h
    obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp h
    have hpx : p.fst = x := by simpa using List.find?_some hp
    obtain ⟨px, pv⟩ := p
    simp_all

open SVal

theorem ConcrMap.list_comp_find_noDups (ρ : ConcrMap) (x : LVar) (v : Val) : (ρ.toList.find? ((fun x_1 ↦ x_1.fst == x) ∘ fun x ↦ (x.fst, val x.snd)) = some (x, v)) ↔ ((x, v) ∈ ρ.toList) := by
  exact ConcrMap.list_find_noDups ρ x v

@[simp] theorem ConcrMap.toState_isConcrete (ρ : ConcrMap) : ρ.toState.isConcrete := by
  simp [*]
  intro x1 sv x2 v h1 h2 h3
  rw [← h3]
  grind only

theorem ConcrMap.mem_applyOnState (ρ : ConcrMap) (σ : SymState) (x : LVar) (sv : SVal) :
    (x, sv) ∈ (ρ.applyOnState σ).toList ↔
      (∃ v, (x, v) ∈ ρ.toList ∧ sv = val v) ∨ ((x, sv) ∈ σ.toList ∧ ¬ρ.contains x) := by
  simp only [applyOnState, toState, SymState.toList, AssocList.toList_mapVal,
    List.toList_toAssocList, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq,
    toList, contains, decide_eq_true_eq]
  constructor
  · rintro (⟨⟨a, b⟩, hab, rfl, rfl⟩ | ⟨h, hc⟩)
    · exact Or.inl ⟨b, hab, rfl⟩
    · exact Or.inr ⟨h, hc⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨h, hc⟩)
    · exact Or.inl ⟨(x, v), hv, rfl, rfl⟩
    · exact Or.inr ⟨h, hc⟩

theorem ConcrMap.states_applyOnTrace (ρ : ConcrMap) (τ : SymTrace) :
    SymTrace.states (τ.map ρ.applyOnTraceElem) = τ.states.map ρ.applyOnState := by
  induction τ with
  | nil => rfl
  | cons t τ ih => cases t <;> simp_all

theorem SymTrace.symb_isEmpty_of (τ : SymTrace) (h : ∀ σ ∈ τ.states, σ.isConcrete) :
    τ.symb.isEmpty := by
  simp at h ⊢
  exact h

-- Prop. 2.7.
@[simp] theorem ConcrMap.applyOnState_isConcrete (ρ : ConcrMap) (σ : SymState) (h : ρ.isFor σ) : (ρ.applyOnState σ).isConcrete := by
  have hsymb : ∀ x, (x, sym) ∈ σ.toList → ρ.contains x := by
    intro x hx
    simp only [isFor, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact h.1 x (by simpa [SymState.symb] using hx)
  simp only [SymState.isConcrete, SymState.symb, List.isEmpty_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, beq_iff_eq, Prod.forall]
  intro x sv hmem hsv
  subst hsv
  rcases (ρ.mem_applyOnState σ x sym).mp hmem with ⟨v, _, hv⟩ | ⟨hm, hc⟩
  · cases hv
  · exact hc (hsymb x hm)

theorem ConcrMap.applyOnState_not_in_ρ (ρ : ConcrMap) (σ : SymState) (x : LVar) (v : Val) (not_in_ρ : ¬(x ∈ ρ.dom)) (in_σ : (x, val v) ∈ σ.toList) : List.find? (fun a ↦ (!(ρ.list.toList).any fun x ↦ x.fst == a.fst) && decide (a.fst = x)) (σ.list.toList) =
  some (x, val v) := by
  have hp : (fun a : LVar × SVal ↦ (!(ρ.list.toList).any fun x ↦ x.fst == a.fst) && decide (a.fst = x)) =
      (fun a ↦ a.fst == x) := by
    funext ⟨y, _⟩
    by_cases hy : y = x
    · subst hy
      simp only [dom, toList, List.mem_map, not_exists, not_and] at not_in_ρ
      simpa using fun a b h ha => not_in_ρ (a, b) h ha
    · simp [hy]
  rw [hp]
  exact (SymState.list_find_noDups σ x (val v)).mpr in_σ

@[simp] theorem ConcrMap.applyOnTraceElem_kindStaysSame (ρ : ConcrMap) (t : _root_.TraceElem) : (ρ.applyOnTraceElem t).isState = t.isState ∧ (ρ.applyOnTraceElem t).isEvent = t.isEvent := by
  cases t <;> simp

theorem ConcrMap.isForTr_cons (ρ : ConcrMap) (t : _root_.TraceElem) (τ : SymTrace) (hFor : ρ.isForTr (t :: τ)) : ρ.isForTr τ := by
  simp only [isForTr, List.all_eq_true] at hFor ⊢
  intro σ hσ
  apply hFor
  cases t <;> simp [hσ]

@[simp] theorem ConcrMap.applyOnTr_symb_isEmpty (ρ : ConcrMap) (τ : SymTrace) (hFor : ρ.isForTr τ) : (ρ.applyOnTrace τ).symb.isEmpty := by
  simp only [isForTr, List.all_eq_true] at hFor
  apply SymTrace.symb_isEmpty_of
  simp only [applyOnTrace, states_applyOnTrace, List.mem_map]
  rintro _ ⟨σ, hσ, rfl⟩
  exact ρ.applyOnState_isConcrete σ (hFor σ hσ)

theorem ConcrMap.applyOnTrace_allStatesAgree (ρ : ConcrMap) (τ : SymTrace) (hFor : ρ.isForTr τ) :
  (ρ.applyOnTrace τ).states.all (fun σ => σ.dom.all (fun x => σ.symb.contains x || ¬(ρ.applyOnTrace τ).symb.contains x)) := by
  have h := List.isEmpty_iff.mp (applyOnTr_symb_isEmpty ρ τ hFor)
  simp [-applyOnTrace, -SymTrace.symb, h]

theorem ConcrMap.mem_vars_applyOnEvent (ρ : ConcrMap) (ev : EventMarker) (x : LVar)
    (h : x ∈ (ρ.applyOnEvent ev).vars) : x ∈ ev.vars ∧ ¬ρ.contains x := by
  simp only [applyOnEvent, EventMarker.vars, List.mem_filterMap, List.mem_map] at h ⊢
  obtain ⟨_, ⟨e, he, rfl⟩, hx⟩ := h
  rcases e with y | v
  · cases hf : ρ.find? y with
    | some v =>
      dsimp only at hx
      rw [hf] at hx
      cases hx
    | none =>
      dsimp only at hx
      rw [hf] at hx
      cases hx
      refine ⟨⟨_, he, rfl⟩, fun hc => ?_⟩
      obtain ⟨v, hv⟩ : ∃ v, (x, v) ∈ ρ.toList := by simpa using hc
      have := (find_no_dups ρ x v).mpr hv
      rw [hf] at this
      cases this
  · simp at hx

theorem SymTrace.mem_symb (τ : SymTrace) (x : LVar) (h : x ∈ τ.symb) :
    ∃ σ ∈ τ.states, (x, sym) ∈ σ.toList := by
  simp only [symb, List.foldl_append_eq_append, List.nil_append] at h
  simp at h
  obtain ⟨_, ⟨σ, hσ, rfl⟩, hx⟩ := h
  exact ⟨σ, hσ, by simpa using hx⟩

theorem ConcrMap.mem_events_applyOnTrace (ρ : ConcrMap) (τ : SymTrace) (ev' : EventMarker)
    (h : ev' ∈ SymTrace.events (τ.map ρ.applyOnTraceElem)) : ∃ ev ∈ τ.events, ev' = ρ.applyOnEvent ev := by
  induction τ with
  | nil => simp at h
  | cons t τ ih =>
    cases t with
    | state σ =>
      simp only [List.map_cons, applyOnTraceElem, SymTrace.events, List.filterMap_cons] at h ⊢
      exact ih h
    | event σ1 ev σ2 =>
      simp only [List.map_cons, applyOnTraceElem, SymTrace.events, List.filterMap_cons,
        List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact ⟨ev, Or.inl rfl, rfl⟩
      · obtain ⟨e, he, rfl⟩ := ih h
        exact ⟨e, Or.inr he, rfl⟩

theorem ConcrMap.applyOnTrace_allEventVarsSym (ρ : ConcrMap) (τ : SymTrace) (hFor : ρ.isForTr τ) (hWF : τ.wellFormed) :
  (ρ.applyOnTrace τ).events.all (fun ev => ev.vars.all (fun x => (ρ.applyOnTrace τ).symb.contains x)) := by
  simp only [isForTr, List.all_eq_true] at hFor
  simp only [SymTrace.wellFormed, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hWF
  simp only [List.all_eq_true]
  intro ev' hev' x hx
  exfalso
  obtain ⟨ev, hev, rfl⟩ := mem_events_applyOnTrace ρ τ ev' hev'
  obtain ⟨hxv, hnc⟩ := mem_vars_applyOnEvent ρ ev x hx
  obtain ⟨σ, hσ, hxσ⟩ := SymTrace.mem_symb τ x (by simpa using hWF.2.1 ev hev x hxv)
  have hfor := hFor σ hσ
  simp only [isFor, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfor
  exact hnc (hfor.1 x (by simpa [SymState.symb] using hxσ))

theorem ConcrMap.applyOnState_extends (ρ : ConcrMap) (σ1 σ2 : SymState) (h : σ1.extends σ2) :
    (ρ.applyOnState σ1).extends (ρ.applyOnState σ2) := by
  rw [SymState.extends_iff] at h ⊢
  intro x sv hx
  rw [mem_applyOnState] at hx ⊢
  rcases hx with hρ | ⟨hσ, hc⟩
  · exact Or.inl hρ
  · exact Or.inr ⟨h x sv hσ, hc⟩

theorem ConcrMap.applyOnTrace_allEventsSurrounded (ρ : ConcrMap) (τ : SymTrace) (hFor : ρ.isForTr τ) (es : τ.eventsSurroundedByFittingStates) :
  (ρ.applyOnTrace τ).eventsSurroundedByFittingStates := by
  induction τ with
  | nil => rfl
  | cons t τ ih =>
    have hFor' := isForTr_cons ρ t τ hFor
    cases t with
    | state σ => exact ih hFor' es
    | event σ1 ev σ2 =>
      simp only [applyOnTrace, List.map_cons, applyOnTraceElem,
        SymTrace.eventsSurroundedByFittingStates, Bool.decide_and, Bool.and_eq_true,
        decide_eq_true_eq] at es ih ⊢
      exact ⟨ρ.applyOnState_extends σ2 σ1 es.1, ih hFor' es.2⟩

-- Prop. 2.12.
@[simp] theorem ConcrMap.applyOnTrace_isConcrete (ρ : ConcrMap) (τ : SymTrace) (hFor : ρ.isForTr τ) (hWF : τ.wellFormed) : (ρ.applyOnTrace τ).isConcrete := by
  have es : τ.eventsSurroundedByFittingStates := by
    simp only [SymTrace.wellFormed, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at hWF
    exact hWF.2.2
  simp only [SymTrace.isConcrete, SymTrace.wellFormed, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨applyOnTrace_allStatesAgree ρ τ hFor, applyOnTrace_allEventVarsSym ρ τ hFor hWF,
    applyOnTrace_allEventsSurrounded ρ τ hFor es⟩, applyOnTr_symb_isEmpty ρ τ hFor⟩

