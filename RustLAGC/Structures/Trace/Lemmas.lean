import RustLAGC.Structures.Trace.Basic

theorem ConcrMap.find_no_dups (ρ : ConcrMap) (x : LVar) (v : Val)
    : (ρ.find? x = some v) ↔ ((x, v) ∈ ρ.toList) := by
  simp only [ConcrMap.find?, ConcrMap.toList]
  exact ρ.list.find?_eq_some_iff_mem ρ.noDups x v

theorem ConcrMap.list_find_noDups (ρ : ConcrMap) (x : LVar) (v : Val)
    : (ρ.toList.find? (fun y => y.fst == x) = some (x, v)) ↔ ((x, v) ∈ ρ.toList) :=
  ρ.list.find?_toList_eq_some_iff_mem ρ.noDups x v

open SVal

theorem ConcrMap.mem_applyOnState (ρ : ConcrMap) (σ : SymState) (x : LVar) (sv : SVal)
    : (x, sv) ∈ (ρ.applyOnState σ).toList
      ↔ ∃ s, (x, s) ∈ σ.toList ∧ sv = ρ.applyOnSVal x s := by
  simp only [applyOnState, SymState.toList, AssocList.toList_mapVal, List.mem_map,
    Prod.mk.injEq, Prod.exists]
  grind

/-- `applyOnState` is the set `ρ • σ` of Def. 2.6, if `ρ` is a concretization mapping for `σ`. -/
theorem ConcrMap.mem_applyOnState_iff (ρ : ConcrMap) (σ : SymState) (h : ρ.isFor σ)
    (x : LVar) (sv : SVal)
    : (x, sv) ∈ (ρ.applyOnState σ).toList
      ↔ (x ∈ σ.symb ∧ ∃ v, ρ.find? x = some v ∧ sv = val v)
        ∨ ((x, sv) ∈ σ.toList ∧ ¬ρ.contains x) := by
  have hc : ρ.contains x ↔ ∃ v, ρ.find? x = some v := by
    simp only [find_no_dups, contains, AssocList.contains_eq, List.any_eq_true,
      beq_iff_eq]
    exact ⟨fun ⟨⟨_, v⟩, hv, h⟩ => ⟨v, h ▸ hv⟩, fun ⟨v, hv⟩ => ⟨_, hv, rfl⟩⟩
  have hs : x ∈ σ.symb ↔ (x, sym) ∈ σ.toList := by simp
  simp only [isFor, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
    at h
  rw [mem_applyOnState, hs, hc]
  constructor
  · rintro ⟨s, hm, rfl⟩
    cases s with
    | sym =>
        obtain ⟨v, hv⟩ := hc.mp (h.1 x (hs.mpr hm))
        exact .inl ⟨hm, v, hv, by simp only [applyOnSVal, hv]⟩
    | val v =>
        refine .inr ⟨hm, fun hn => ?_⟩
        have h2 := h.2 x (List.mem_map.mpr ⟨_, hm, rfl⟩)
        rw [hc.mpr hn, (σ.find_noDups x _).mpr hm] at h2
        cases h2
  · rintro (⟨hm, v, hv, rfl⟩ | ⟨hm, hn⟩)
    · exact ⟨_, hm, by simp only [applyOnSVal, hv]⟩
    · refine ⟨sv, hm, ?_⟩
      cases sv with
      | sym => exact absurd (hc.mp (h.1 x (hs.mpr hm))) hn
      | val v => rfl

/-- The concretization of a state has the same variables. -/
theorem ConcrMap.dom_applyOnState (ρ : ConcrMap) (σ : SymState)
    : (ρ.applyOnState σ).dom = σ.dom := by
  simp [applyOnState]

/-- Only the symbolic variables change. -/
theorem ConcrMap.applyOnState_val (ρ : ConcrMap) (σ : SymState) (x : LVar) (v : Val)
    (h : (x, val v) ∈ σ.toList)
    : (x, val v) ∈ (ρ.applyOnState σ).toList :=
  (ρ.mem_applyOnState σ x _).mpr ⟨_, h, rfl⟩

theorem ConcrMap.states_applyOnTrace (ρ : ConcrMap) (τ : SymTrace)
    : SymTrace.states (τ.map ρ.applyOnTraceElem) = τ.states.map ρ.applyOnState := by
  induction τ with
  | nil => rfl
  | cons t τ ih => cases t <;> simp_all [applyOnTraceElem]

theorem SymTrace.symb_isEmpty_of (τ : SymTrace) (h : ∀ σ ∈ τ.states, σ.isConcrete)
    : τ.symb.isEmpty := by
  simp at h ⊢
  exact h

-- Prop. 2.7.
@[simp]
theorem ConcrMap.applyOnState_isConcrete (ρ : ConcrMap) (σ : SymState) (h : ρ.isFor σ)
    : (ρ.applyOnState σ).isConcrete := by
  simp only [isFor, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
    at h
  simp only [SymState.isConcrete, SymState.symb, List.isEmpty_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, beq_iff_eq, Prod.forall]
  rintro x _ hmem rfl
  obtain ⟨s, hm, hs⟩ := (ρ.mem_applyOnState σ x sym).mp hmem
  cases s with
  | val v => cases hs
  | sym =>
      have hc := h.1 x (by simpa [SymState.symb] using hm)
      simp only [contains, AssocList.contains_eq, List.any_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨_, v⟩, hv, rfl⟩ := hc
      rw [applyOnSVal, (ρ.find_no_dups _ v).mpr hv] at hs
      cases hs

@[simp]
theorem ConcrMap.applyOnTraceElem_kindStaysSame (ρ : ConcrMap) (t : _root_.TraceElem)
    : (ρ.applyOnTraceElem t).isState = t.isState
      ∧ (ρ.applyOnTraceElem t).isEvent = t.isEvent := by
  cases t <;> simp [applyOnTraceElem]

theorem ConcrMap.isForTr_cons (ρ : ConcrMap) (t : _root_.TraceElem) (τ : SymTrace)
    (hFor : ρ.isForTr (t :: τ))
    : ρ.isForTr τ := by
  cases t <;> simp_all [-isFor]

@[simp]
theorem ConcrMap.applyOnTr_symb_isEmpty (ρ : ConcrMap) (τ : SymTrace) (hFor : ρ.isForTr τ)
    : (ρ.applyOnTrace τ).symb.isEmpty := by
  simp only [isForTr, List.all_eq_true] at hFor
  apply SymTrace.symb_isEmpty_of
  simp only [applyOnTrace, states_applyOnTrace, List.mem_map]
  rintro _ ⟨σ, hσ, rfl⟩
  exact ρ.applyOnState_isConcrete σ (hFor σ hσ)

theorem ConcrMap.applyOnTrace_allStatesAgree (ρ : ConcrMap) (τ : SymTrace)
    (hFor : ρ.isForTr τ)
    : (ρ.applyOnTrace τ).states.all
        (fun σ =>
          σ.dom.all
            (fun x => σ.symb.contains x || ¬(ρ.applyOnTrace τ).symb.contains x)) := by
  have h := List.isEmpty_iff.mp (applyOnTr_symb_isEmpty ρ τ hFor)
  simp [-SymTrace.symb, h]

theorem ConcrMap.applyOnEvPar_eq_var (ρ : ConcrMap) (ep : EvPar) (x : LVar)
    (h : ρ.applyOnEvPar ep = .var x)
    : ep = .var x ∧ ¬ρ.contains x := by
  cases ep with
  | val v => simp at h
  | var y =>
      cases hf : ρ.find? y with
      | some v => simp only [applyOnEvPar, hf] at h; cases h
      | none =>
          simp only [applyOnEvPar, hf, EvPar.var.injEq] at h
          subst h
          refine ⟨rfl, fun hc => ?_⟩
          simp at hf hc
          obtain ⟨b, hm⟩ := hc
          exact hf y b hm rfl

theorem ConcrMap.mem_vars_applyOnEvent (ρ : ConcrMap) (ev : EventMarker) (x : LVar)
    (h : x ∈ (ρ.applyOnEvent ev).vars)
    : x ∈ ev.vars ∧ ¬ρ.contains x := by
  cases ev with
  | panicEv | invEv | retEv => simp at h
  | invREv foo i eps =>
      simp only [applyOnEvent, EventMarker.vars, List.mem_filterMap, List.mem_map] at h ⊢
      obtain ⟨_, ⟨ep, hep, rfl⟩, hx⟩ := h
      split at hx
      · rename_i y hy
        cases hx
        obtain ⟨rfl, hnc⟩ := ρ.applyOnEvPar_eq_var ep x hy
        exact ⟨⟨_, hep, rfl⟩, hnc⟩
      · cases hx
  | compREv i ep =>
      simp only [applyOnEvent, EventMarker.vars] at h ⊢
      split at h
      · rename_i y hy
        simp only [List.mem_singleton] at h
        subst h
        obtain ⟨rfl, hnc⟩ := ρ.applyOnEvPar_eq_var ep x hy
        exact ⟨by simp, hnc⟩
      · simp at h

theorem SymTrace.mem_symb (τ : SymTrace) (x : LVar) (h : x ∈ τ.symb)
    : ∃ σ ∈ τ.states, (x, sym) ∈ σ.toList := by
  simp at h
  obtain ⟨_, ⟨σ, hσ, rfl⟩, hx⟩ := h
  exact ⟨σ, hσ, by simpa using hx⟩

theorem ConcrMap.mem_events_applyOnTrace (ρ : ConcrMap) (τ : SymTrace) (ev' : EventMarker)
    (h : ev' ∈ SymTrace.events (τ.map ρ.applyOnTraceElem))
    : ∃ ev ∈ τ.events, ev' = ρ.applyOnEvent ev := by
  induction τ with
  | nil => simp at h
  | cons t τ ih =>
      cases t with
      | state σ => exact ih h
      | event σ1 ev σ2 =>
          simp only [List.map_cons, applyOnTraceElem, SymTrace.events,
            List.filterMap_cons, List.mem_cons]
            at h ⊢
          rcases h with rfl | h
          · exact ⟨ev, Or.inl rfl, rfl⟩
          · obtain ⟨e, he, rfl⟩ := ih h
            exact ⟨e, Or.inr he, rfl⟩

theorem ConcrMap.applyOnTrace_allEventVarsSym (ρ : ConcrMap) (τ : SymTrace)
    (hFor : ρ.isForTr τ) (hWF : τ.wellFormed)
    : (ρ.applyOnTrace τ).events.all
        (fun ev => ev.vars.all (fun x => (ρ.applyOnTrace τ).symb.contains x)) := by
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
  simp only [isFor, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
    at hfor
  exact hnc (hfor.1 x (by simpa [SymState.symb] using hxσ))

theorem ConcrMap.applyOnState_extends (ρ : ConcrMap) (σ1 σ2 : SymState)
    (h : σ1.extends σ2)
    : (ρ.applyOnState σ1).extends (ρ.applyOnState σ2) := by
  rw [SymState.extends_iff] at h ⊢
  intro x sv hx
  rw [mem_applyOnState] at hx ⊢
  obtain ⟨s, hs, rfl⟩ := hx
  exact ⟨s, h x s hs, rfl⟩

theorem ConcrMap.applyOnTrace_allEventsSurrounded (ρ : ConcrMap) (τ : SymTrace)
    (hFor : ρ.isForTr τ) (es : τ.eventsSurroundedByFittingStates)
    : (ρ.applyOnTrace τ).eventsSurroundedByFittingStates := by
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
@[simp]
theorem ConcrMap.applyOnTrace_isConcrete (ρ : ConcrMap) (τ : SymTrace)
    (hFor : ρ.isForTr τ) (hWF : τ.wellFormed)
    : (ρ.applyOnTrace τ).isConcrete := by
  have hWF' := hWF
  simp only [SymTrace.isConcrete, SymTrace.wellFormed, Bool.decide_and, Bool.and_eq_true,
    decide_eq_true_eq] at hWF' ⊢
  exact ⟨⟨applyOnTrace_allStatesAgree ρ τ hFor, applyOnTrace_allEventVarsSym ρ τ hFor hWF,
    applyOnTrace_allEventsSurrounded ρ τ hFor hWF'.2.2⟩, applyOnTr_symb_isEmpty ρ τ hFor⟩

/-! ### Events modulo renaming -/

theorem EvPar.rename_id (ep : EvPar) : ep.rename .id = ep := by
  cases ep <;> simp [Val.rename_id]

theorem EvPar.rename_inv (ep : EvPar) (r : Renaming) (h : r.bijective)
    : (ep.rename r).rename r.inv = ep := by
  cases ep with
  | var x => simp [h.2.2.2.2.1]
  | val v => simp only [EvPar.rename, Val.rename_inv v r h]

theorem EvPar.rename_compose (ep : EvPar) (r1 r2 : Renaming)
    : (ep.rename r1).rename r2 = ep.rename (r1.compose r2) := by
  cases ep with
  | var x => simp
  | val v => simp only [EvPar.rename, Val.rename_compose]

theorem EventMarker.rename_id (ev : EventMarker) : ev.rename .id = ev := by
  cases ev <;> simp [Val.rename_id, EvPar.rename_id, -EvPar.rename]

theorem EventMarker.rename_inv (ev : EventMarker) (r : Renaming) (h : r.bijective)
    : (ev.rename r).rename r.inv = ev := by
  have hc : ∀ i, r.inv.call (r.call i) = i := h.2.2.2.2.2.2.2.2
  cases ev <;> simp only [EventMarker.rename, hc, List.map_map, Function.comp_def,
    Val.rename_inv _ r h, EvPar.rename_inv _ r h, List.map_id_fun', id_eq]

theorem EventMarker.rename_compose (ev : EventMarker) (r1 r2 : Renaming)
    : (ev.rename r1).rename r2 = ev.rename (r1.compose r2) := by
  cases ev <;> simp only [EventMarker.rename, List.map_map, Function.comp_def,
    Val.rename_compose, EvPar.rename_compose] <;> rfl

theorem EventMarker.eqModR.refl (ev : EventMarker) (xs : List LVar)
    : ev.eqModR ev xs (fun i => i) :=
  ⟨.id, by simp, rfl, fun _ _ => rfl, ev.rename_id.symm⟩

theorem EventMarker.eqModR.symm {ev1 ev2 : EventMarker} {xs : List LVar} {r : Renaming}
    (hr : r.bijective) (h : ev1.eqModR ev2 xs r.call)
    : ev2.eqModR ev1 xs r.inv.call := by
  obtain ⟨r', hr', hc, hx, rfl⟩ := h
  refine ⟨r'.inv, r'.inv_bij hr', ?_, fun x hxs => ?_, (ev1.rename_inv r' hr').symm⟩
  · funext i
    obtain ⟨j, rfl⟩ := hr.2.2.2.2.2.2.2.1 i
    exact (congrArg r'.callInv (congrFun hc j)).symm.trans
      ((hr'.2.2.2.2.2.2.2.2 j).trans (hr.2.2.2.2.2.2.2.2 j).symm)
  · exact (congrArg r'.varInv (hx x hxs)).symm.trans (hr'.2.2.2.2.1 x)

theorem EventMarker.eqModR.trans {ev1 ev2 ev3 : EventMarker} {xs : List LVar}
    {κ1 κ2 : CId → CId} (h1 : ev1.eqModR ev2 xs κ1) (h2 : ev2.eqModR ev3 xs κ2)
    : ev1.eqModR ev3 xs (fun i => κ2 (κ1 i)) := by
  obtain ⟨r1, hr1, rfl, hx1, rfl⟩ := h1
  obtain ⟨r2, hr2, rfl, hx2, rfl⟩ := h2
  exact ⟨r1.compose r2, Renaming.compose_bij r1 r2 hr1 hr2, rfl,
    fun x hx => by simp [hx1 x hx, hx2 x hx], ev1.rename_compose r1 r2⟩
