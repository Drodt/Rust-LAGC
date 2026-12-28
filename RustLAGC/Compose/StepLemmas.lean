import RustLAGC.Compose.Lemmas
import RustLAGC.Eval.AlphaRules

/-!
  How a trace is extended by one step: `chop` and `wf` for the last element. Used for the proof of
  Lemma 3.23, (53).
-/

open SymTrace

deriving instance ReflBEq, LawfulBEq for EvPar
deriving instance ReflBEq, LawfulBEq for EventMarker

/-! ### Concretization of single states -/

theorem SymState.isConcrete_iff_symb (σ : SymState) : σ.isConcrete ↔ σ.symb = [] := by
  simp only [SymState.isConcrete, List.isEmpty_iff]

theorem ConcrMap.contains_iff (ρ : ConcrMap) (x : LVar)
    : ρ.contains x ↔ ∃ v, ρ.find? x = some v := by
  simp only [ConcrMap.contains, AssocList.contains_eq, ConcrMap.find_no_dups,
    ConcrMap.toList]
  simp

theorem ConcrMap.isFor_iff (ρ : ConcrMap) (σ : SymState)
    : ρ.isFor σ ↔ ∀ x ∈ σ.dom, ((∃ v, ρ.find? x = some v) ↔ σ.find? x = some .sym) := by
  have hb : ∀ x, ((ρ.contains x == (σ.find? x == some .sym)) = true)
      ↔ ((∃ v, ρ.find? x = some v) ↔ σ.find? x = some .sym) := by
    intro x
    rw [← ρ.contains_iff, beq_iff_eq, Bool.eq_iff_iff, beq_iff_eq]
  simp only [ConcrMap.isFor, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨_, h⟩ x hx; exact (hb x).mp (h x hx)
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => (hb x).mpr (h x hx)⟩
    have h1 := (σ.find_noDups x .sym).mpr (σ.inSymb_isSym x hx)
    exact (ρ.contains_iff x).mpr ((h x (σ.inSymb_inDom x hx)).mpr h1)

/-- The concretization of a new symbolic variable. -/
theorem ConcrMap.fill_insert_sym (ρ : ConcrMap) (σ : SymState) {X : LVar} {v : Val}
    (hX : X ∉ σ.dom) (hv : ρ.find? X = some v)
    : ρ.fill (σ.insert X .sym) = (ρ.fill σ).insert X (.val v) := by
  have h1 : ∀ s, σ.list.insert X s = .cons X s σ.list := by
    intro s
    rw [AssocList.insert, ite_eq_right]
    simpa [AssocList.contains_eq] using hX
  have h2 : ∀ s, (σ.list.mapVal ρ.fillVal).insert X s = .cons X s (σ.list.mapVal ρ.fillVal) := by
    intro s
    rw [AssocList.insert, ite_eq_right]
    rw [AssocList.contains_mapVal]
    simpa [AssocList.contains_eq] using hX
  simp only [ConcrMap.fill, SymState.insert, h1, h2, AssocList.mapVal, ConcrMap.fillVal]
  simp only [ConcrMap.find?] at hv ⊢
  simp only [hv]

theorem ConcrMap.dom_fill (ρ : ConcrMap) (σ : SymState) : (ρ.fill σ).dom = σ.dom := by
  simp [ConcrMap.fill]

/-! ### `chop` for the last element -/

/-- The trace without its last element, if that is a state. An event replaces this state. -/
def SymTrace.base (sh : SymTrace) : SymTrace :=
  match sh.getLast? with
  | some (.state _) => sh.dropLast
  | _ => sh

/-- `sh ++ [σ]` mentions the variables of `sh` and `σ`. -/
theorem SymTrace.containsVar_state (sh : SymTrace) (σ : SymState) (x : LVar)
    : containsVar (sh ++ [.state σ]) x ↔ sh.containsVar x ∨ x ∈ σ.dom := by
  have h : ∀ sh sh' : SymTrace, states (sh ++ sh') = states sh ++ states sh' := by
    intro sh sh'
    induction sh with
    | nil => rfl
    | cons te sh ih => cases te <;> simp [ih, -SymState.dom]
  simp [containsVar, h, -SymState.dom]

/-- Replacing the last state `σ` by an event that starts in `σ` keeps all variables. -/
theorem SymTrace.containsVar_event {sh : SymTrace} {σ : SymState} (hl : sh.last? = some σ)
    (ev : EventMarker) (τ : SymState) (x : LVar)
    : containsVar (sh.base ++ [.event σ ev τ]) x ↔ sh.containsVar x ∨ x ∈ τ.dom := by
  have h : ∀ sh sh' : SymTrace, states (sh ++ sh') = states sh ++ states sh' := by
    intro sh sh'
    induction sh with
    | nil => rfl
    | cons te sh ih => cases te <;> simp [ih, -SymState.dom]
  rcases List.eq_nil_or_concat sh with rfl | ⟨l, a, rfl⟩
  · simp at hl
  · rw [List.concat_eq_append] at hl ⊢
    cases a <;> simp [SymTrace.last?] at hl <;> subst hl
      <;> simp [base, containsVar, h, -SymState.dom, or_assoc]

theorem SymTrace.containsVar_finite (sh : SymTrace)
    : ∃ L : List LVar, ∀ x, sh.containsVar x → x ∈ L :=
  ⟨sh.states.flatMap (·.dom), by simp [containsVar, -SymState.dom]⟩

theorem SymTrace.events_base (sh : SymTrace) : sh.base.events = sh.events := by
  unfold base
  split
  · rename_i h
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
    simp
  · rfl

theorem chop_event_iff {sh s : SymTrace} {σ τ : SymState} {ev : EventMarker}
    (hl : sh.last? = some σ)
    : chop sh [.event σ ev τ] = some s ↔ s = sh.base ++ [.event σ ev τ] := by
  unfold SymTrace.last? at hl
  unfold chop SymTrace.base
  split at hl <;> simp_all [SymState.beq_refl, eq_comm]

theorem chop_states_iff {sh s : SymTrace} {σ τ : SymState} (hl : sh.last? = some σ)
    : chop sh [.state σ, .state τ] = some s ↔ s = sh ++ [.state τ] := by
  rw [chop_states hl]; simp [eq_comm]

theorem chop_singleton_iff {sh s : SymTrace} {σ : SymState} (hl : sh.last? = some σ)
    : chop sh [.state σ] = some s ↔ s = sh := by
  have := chop_singleton hl
  simp only [SymTrace.singleton] at this
  rw [this]; simp [eq_comm]

/-! ### `wf` for the last element -/

/-- The condition of `isConcrete` for one element. -/
def TraceElem.ok : _root_.TraceElem → Prop
  | .state σ => σ.isConcrete
  | .event σ ev τ => σ.isConcrete ∧ τ.isConcrete ∧ ev.vars = [] ∧ τ.extends σ

theorem SymTrace.isConcrete_iff (sh : SymTrace) : sh.isConcrete ↔ ∀ te ∈ sh, te.ok := by
  have hs : sh.symb = [] ↔ ∀ σ ∈ sh.states, σ.isConcrete := by
    simp only [SymTrace.symb_eq_flatMap, List.flatMap_eq_nil_iff,
      SymState.isConcrete_iff_symb]
  have h1
      : (∀ te ∈ sh, te.ok)
        ↔ (∀ σ ∈ sh.states, σ.isConcrete)
          ∧ (∀ ev ∈ sh.events, ev.vars = [])
          ∧ sh.eventsSurroundedByFittingStates := by
    clear hs
    induction sh with
    | nil => simp
    | cons te sh ih =>
        cases te with
        | state σ =>
            simp only [List.mem_cons, forall_eq_or_imp, TraceElem.ok, SymTrace.states,
              SymTrace.eventsSurroundedByFittingStates]
            simp only [SymTrace.events, List.filterMap_cons]
            tauto
        | event σ ev τ =>
            simp only [List.mem_cons, forall_eq_or_imp, TraceElem.ok, SymTrace.states,
              SymTrace.eventsSurroundedByFittingStates, List.cons_append, List.nil_append]
            simp only [SymTrace.events, List.filterMap_cons, List.mem_cons,
              forall_eq_or_imp, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq]
            tauto
  rw [h1, ← hs]
  simp only [SymTrace.isConcrete, SymTrace.wellFormed, Bool.decide_and, Bool.and_eq_true,
    decide_eq_true_eq, List.isEmpty_iff]
  constructor
  · rintro ⟨⟨_, h2, h3⟩, h4⟩
    refine ⟨h4, fun ev hev => ?_, h3⟩
    have := List.all_eq_true.mp h2 ev hev
    rw [h4] at this
    exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
      have := List.all_eq_true.mp this x hx; simp at this
  · rintro ⟨h4, h2, h3⟩
    refine ⟨⟨?_, ?_, h3⟩, h4⟩
    · simp [h4, -SymTrace.symb]
    · refine List.all_eq_true.mpr fun ev hev => ?_
      rw [h2 ev hev]; rfl

theorem containsEv_iff {evs : List EventMarker} {ev : EventMarker}
    : containsEv evs ev ↔ ev ∈ evs := by
  induction evs with
  | nil => simp
  | cons e evs ih => simp only [containsEv, List.mem_cons]; rw [← ih]; split <;> grind

theorem containsInvEv_iff {evs : List EventMarker} {i : CId}
    : containsInvEvWithCId evs i ↔ ∃ f vs, .invEv f i vs ∈ evs := by
  induction evs with
  | nil => simp
  | cons e evs ih =>
      cases e <;> simp only [containsInvEvWithCId, List.mem_cons, reduceCtorEq, false_or, ih]
      split
      · simp_all
        exact ⟨_, _, .inl ⟨rfl, rfl⟩⟩
      · simp_all

theorem wf_iff {sh : SymTrace} : wf sh ↔ (∀ te ∈ sh, te.ok) ∧ wfBase sh.reverse := by
  simp only [wf, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq,
    SymTrace.isConcrete_iff]

theorem wf_state_iff {sh : SymTrace} {τ : SymState} (hne : sh ≠ [])
    : wf (sh ++ [.state τ]) ↔ wf sh ∧ τ.isConcrete ∧ .panicEv ∉ sh.events := by
  simp only [wf_iff, List.mem_append, List.mem_singleton, List.reverse_append,
    List.reverse_singleton, List.singleton_append]
  have : wfBase (.state τ :: sh.reverse) ↔ wfBase sh.reverse ∧ .panicEv ∉ sh.events := by
    have hr : sh.reverse ≠ [] := by simpa using hne
    rcases hs : sh.reverse with _ | ⟨a, l⟩
    · exact absurd hs hr
    · rw [wfBase]
      · rw [← hs]
        simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, containsEv_iff]
        simp only [SymTrace.events, List.filterMap_reverse, List.mem_reverse]
      · simp
  rw [this]
  simp only [or_imp, forall_and, forall_eq, TraceElem.ok]
  tauto

theorem wf_event_iff {sh : SymTrace} {σ τ : SymState} {ev : EventMarker}
    : wf (sh ++ [.event σ ev τ])
      ↔ wf sh
        ∧ (TraceElem.event σ ev τ).ok
        ∧ wfEv ev sh.reverse
        ∧ .panicEv ∉ sh.events := by
  simp only [wf_iff, List.mem_append, List.mem_singleton, List.reverse_append,
    List.reverse_singleton, List.singleton_append, wfBase, Bool.decide_and,
    Bool.and_eq_true, decide_eq_true_eq, containsEv_iff]
  simp only [SymTrace.events, List.filterMap_reverse, List.mem_reverse, or_imp,
    forall_and, forall_eq]
  tauto

theorem wf_base {sh : SymTrace} (h : wf sh) : wf sh.base := by
  unfold SymTrace.base
  split
  · rename_i σ hl
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    rw [List.dropLast_concat]
    by_cases hy : ys = []
    · subst hy; rfl
    · exact ((wf_state_iff hy).mp h).1
  · exact h

theorem wfEv_inv_iff {sh : SymTrace} {f : String} {i : CId} {vs : List Val}
    : wfEv (.invEv f i vs) sh.reverse ↔ ¬ ∃ g ws, .invEv g i ws ∈ sh.events := by
  simp only [wfEv, decide_eq_true_eq, containsInvEv_iff]
  simp only [SymTrace.events, List.filterMap_reverse, List.mem_reverse]

theorem wfEv_compR_iff {sh : SymTrace} {i : CId} {v : Val}
    : wfEv (.compREv i (.val v)) sh.reverse ↔ sh.events.getLast? = some (.retEv v) := by
  simp only [wfEv, beq_iff_eq, Option.get!_some]
  simp only [SymTrace.events, List.filterMap_reverse, List.head?_reverse]

theorem wfEv_invR_iff {sh : SymTrace} {f : String} {i : CId} {vs : List Val}
    : wfEv (.invREv f i (vs.map .val)) sh.reverse
      ↔ sh.events.getLast? = some (.invEv f i vs) := by
  have h
      : ∀ g : EvPar → Option Val,
          (∀ v, g (.val v) = some v) → (vs.map EvPar.val).mapM g = some vs := by
    intro g hg
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [List.mapM_cons, ih, hg]
  rw [wfEv, h _ fun _ => rfl]
  simp only [beq_iff_eq, Option.get!_some]
  simp only [SymTrace.events, List.filterMap_reverse, List.head?_reverse]

theorem SymState.extends_refl (σ : SymState) : σ.extends σ :=
  (SymState.extends_iff σ σ).mpr fun _ _ h => h

theorem SymState.insert_extends {σ : SymState} {X : LVar} {s : SVal} (h : X ∉ σ.dom)
    : (σ.insert X s).extends σ := by
  rw [SymState.extends_iff]
  intro x t hx
  rw [← SymState.find_noDups] at hx ⊢
  rw [SymState.find?_insert, ite_eq_right, hx]
  rintro rfl
  exact h (SymState.mem_dom.mpr ⟨t, hx⟩)

theorem last?_ne_nil {sh : SymTrace} {σ : SymState} (h : sh.last? = some σ)
    : sh ≠ [] := by
  rintro rfl; simp at h

/-! ### Rule (36) -/

theorem fill_compR {ρ : ConcrMap} {σ : SymState} {i : CId} {X : LVar} {v : Val}
    (hc : σ.isConcrete) (hX : X ∉ σ.dom) (hv : ρ.find? X = some v)
    : ρ.fillTrace (SymTrace.compREvX σ i X)
      = [.event σ (.compREv i (.val v)) (σ.insert X (.val v))] := by
  have h1 := ρ.fill_insert_sym σ hX hv
  rw [ρ.fill_of_isConcrete σ hc] at h1
  simp only [ConcrMap.fillTrace, SymTrace.compREvX, SymState.updateVar, List.map_cons,
    List.map_nil, ConcrMap.fillElem, h1, ρ.fill_of_isConcrete σ hc, EventMarker.compREvX,
    ConcrMap.applyOnEvent, ConcrMap.applyOnEvPar, hv]

/-- The new variable of rule (36) gets the value that has just been returned. -/
theorem compR_elim {sh s : SymTrace} {ρ : ConcrMap} {σ : SymState} {i : CId} {X : LVar}
    (hl : sh.last? = some σ) (hc : σ.isConcrete) (hX : X ∉ σ.dom)
    (hρ : ρ.isForTr (SymTrace.compREvX σ i X))
    (hs : chop sh (ρ.fillTrace (SymTrace.compREvX σ i X)) = some s) (hw : wf s)
    : ∃ v,
        sh.returned? = some v
        ∧ s = sh.base ++ [.event σ (.compREv i (.val v)) (σ.insert X (.val v))] := by
  have hf : ρ.isFor (σ.insert X .sym) := by
    simp only [ConcrMap.isForTr, SymTrace.compREvX, SymTrace.states, List.append_nil,
      List.all_cons, Bool.and_eq_true]
      at hρ
    exact hρ.2.1
  obtain ⟨v, hv⟩ := ((ρ.isFor_iff _).mp hf X (SymState.dom_insert.mpr (.inl rfl))).mpr
    (by rw [SymState.find?_insert]; simp)
  rw [fill_compR hc hX hv, chop_event_iff hl] at hs
  subst hs
  have := wfEv_compR_iff.mp (wf_event_iff.mp hw).2.2.1
  rw [SymTrace.events_base] at this
  exact ⟨v, by unfold SymTrace.returned?; rw [this], rfl⟩

theorem returned_iff {sh : SymTrace} {v : Val}
    : sh.returned? = some v ↔ sh.events.getLast? = some (.retEv v) := by
  unfold SymTrace.returned?
  split <;> simp_all

theorem compR_intro {sh : SymTrace} {σ : SymState} (i : CId) {X : LVar} {v : Val}
    (hl : sh.last? = some σ) (hX : X ∉ σ.dom) (hw : wf sh)
    (hr : sh.returned? = some v) (hp : .panicEv ∉ sh.events)
    : ∃ (s : SymTrace) (ρ : ConcrMap),
        ρ.isForTr (SymTrace.compREvX σ i X)
        ∧ chop sh (ρ.fillTrace (SymTrace.compREvX σ i X)) = some s
        ∧ wf s := by
  have hc := last_isConcrete hw hl
  let ρ : ConcrMap := ⟨[(X, v)].toAssocList, by simp⟩
  have hv : ρ.find? X = some v := by simp [ρ]
  have hv' : ∀ y, y ≠ X → ρ.find? y = none := by intro y hy; simp [ρ, hy.symm]
  have hd : ∀ y ∈ σ.dom, y ≠ X := fun y hy e => hX (e ▸ hy)
  have hs := (SymState.isConcrete_iff σ).mp hc
  refine ⟨_, ρ, ?_, by rw [fill_compR hc hX hv, chop_event_iff hl], ?_⟩
  · simp only [ConcrMap.isForTr, SymTrace.compREvX, SymTrace.states, List.append_nil,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, ConcrMap.isFor_iff,
      SymState.updateVar]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [hv' x (hd x hx)]; simpa [-SymState.find?] using hs x
    · rw [SymState.find?_insert]
      by_cases h : x = X
      · subst h; simp [hv, -ConcrMap.find?]
      · rw [hv' x h]; simpa [h, -SymState.find?] using hs x
  · refine wf_event_iff.mpr ⟨wf_base hw,
      ⟨hc, SymState.insert_isConcrete X v hc, rfl, SymState.insert_extends hX⟩, ?_, ?_⟩
    · rw [wfEv_compR_iff, SymTrace.events_base]; exact returned_iff.mp hr
    · rwa [SymTrace.events_base]

/-! ### Rule (51) -/

/-- The state after the parameters `Xs` have been bound to `vs`. -/
def SymState.insertAll (σ : SymState) (Xs : List LVar) (vs : List Val) : SymState :=
  (Xs.zip vs).foldl (fun σ Xv => σ.insert Xv.1 (.val Xv.2)) σ

theorem SymState.mem_insertAll {x : LVar} (Xs : List LVar) (vs : List Val) {σ : SymState}
    (h : x ∈ σ.dom)
    : x ∈ (σ.insertAll Xs vs).dom := by
  unfold insertAll
  induction Xs.zip vs generalizing σ with
  | nil => exact h
  | cons p l ih => exact ih (SymState.dom_insert.mpr (.inr h))

theorem ConcrMap.fill_introSymVars (ρ : ConcrMap) {Xs : List LVar} {vs : List Val}
    (h : List.Forall₂ (fun X v => ρ.find? X = some v) Xs vs) (hn : Xs.Nodup)
    (σ : SymState) (hX : ∀ X ∈ Xs, X ∉ σ.dom)
    : ρ.fill (σ.introSymVars Xs) = (ρ.fill σ).insertAll Xs vs := by
  induction h generalizing σ with
  | nil => rfl
  | @cons X v Xs vs hv _ ih =>
      rw [List.nodup_cons] at hn
      have h1 := ih hn.2 (σ.insert X .sym) (fun Y hY hd => by
        rcases SymState.dom_insert.mp hd with rfl | hd
        · exact hn.1 hY
        · exact hX Y (by simp [hY]) hd)
      rw [ρ.fill_insert_sym σ (hX X (by simp)) hv] at h1
      exact h1

theorem SymState.find?_introSymVars (Xs : List LVar) (σ : SymState) (y : LVar)
    : (σ.introSymVars Xs).find? y = if y ∈ Xs then some .sym else σ.find? y := by
  induction Xs generalizing σ with
  | nil => simp
  | cons X Xs ih =>
      have : (σ.introSymVars (X :: Xs)).find? y = ((σ.insert X .sym).introSymVars Xs).find? y := rfl
      rw [this, ih, SymState.find?_insert]
      grind

theorem SymState.insertAll_ok {Xs : List LVar} {vs : List Val}
    (hl : Xs.length = vs.length) (hn : Xs.Nodup) {σ : SymState} (hc : σ.isConcrete)
    (hX : ∀ X ∈ Xs, X ∉ σ.dom)
    : (σ.insertAll Xs vs).isConcrete ∧ (σ.insertAll Xs vs).extends σ := by
  induction Xs generalizing vs σ with
  | nil => exact ⟨hc, σ.extends_refl⟩
  | cons X Xs ih =>
      cases vs with
      | nil => simp at hl
      | cons v vs =>
          rw [List.nodup_cons] at hn
          have h := ih (by simpa using hl) hn.2 (SymState.insert_isConcrete X v hc)
            (fun Y hY hd => by
              rcases SymState.dom_insert.mp hd with rfl | hd
              · exact hn.1 hY
              · exact hX Y (by simp [hY]) hd)
          refine ⟨h.1, ?_⟩
          have h1 := (SymState.extends_iff _ _).mp h.2
          have h2 := (SymState.extends_iff _ _).mp (SymState.insert_extends (s := .val v)
            (hX X (by simp)))
          exact (SymState.extends_iff _ _).mpr fun x sv hx => h1 x sv (h2 x sv hx)

theorem fill_invR {ρ : ConcrMap} {σ : SymState} {f : String} {i : CId} {Xs : List LVar}
    {vs : List Val} (hc : σ.isConcrete) (hX : ∀ X ∈ Xs, X ∉ σ.dom) (hn : Xs.Nodup)
    (hv : List.Forall₂ (fun X v => ρ.find? X = some v) Xs vs)
    : ρ.fillTrace (SymTrace.invREvX σ f i Xs)
      = [.event σ (.invREv f i (vs.map .val)) (σ.insertAll Xs vs)] := by
  have h1 := ρ.fill_introSymVars hv hn σ hX
  rw [ρ.fill_of_isConcrete σ hc] at h1
  have h2 : (Xs.map EvPar.var).map ρ.applyOnEvPar = vs.map .val := by
    clear * - hv
    induction hv with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, ih, ConcrMap.applyOnEvPar, h]
  simp only [ConcrMap.fillTrace, SymTrace.invREvX, List.map_cons, List.map_nil,
    ConcrMap.fillElem, h1, ρ.fill_of_isConcrete σ hc, EventMarker.invREvX,
    ConcrMap.applyOnEvent, h2]

/-- The parameters get the values of the invocation. -/
theorem invR_elim {sh s : SymTrace} {ρ : ConcrMap} {σ : SymState} {f : String} {i : CId}
    {Xs : List LVar} (hl : sh.last? = some σ) (hc : σ.isConcrete)
    (hX : ∀ X ∈ Xs, X ∉ σ.dom) (hn : Xs.Nodup)
    (hρ : ρ.isForTr (SymTrace.invREvX σ f i Xs))
    (hs : chop sh (ρ.fillTrace (SymTrace.invREvX σ f i Xs)) = some s) (hw : wf s)
    : ∃ vs,
        sh.events.getLast? = some (.invEv f i vs)
        ∧ Xs.length = vs.length
        ∧ s = sh.base ++ [.event σ (.invREv f i (vs.map .val)) (σ.insertAll Xs vs)] := by
  have hf : ρ.isFor (σ.introSymVars Xs) := by
    simp only [ConcrMap.isForTr, SymTrace.invREvX, SymTrace.states, List.append_nil,
      List.all_cons, Bool.and_eq_true]
      at hρ
    exact hρ.2.1
  have hv
      : List.Forall₂ (fun X v => ρ.find? X = some v) Xs
          (Xs.map fun X => (ρ.find? X).get!) := by
    have : ∀ X ∈ Xs, ∃ v, ρ.find? X = some v := by
      intro X hX'
      have h1 := SymState.find?_introSymVars Xs σ X
      rw [ite_eq_left hX'] at h1
      exact ((ρ.isFor_iff _).mp hf X (SymState.mem_dom.mpr ⟨_, h1⟩)).mpr h1
    clear * - this
    induction Xs with
    | nil => exact .nil
    | cons X Xs ih =>
        obtain ⟨v, hv⟩ := this X (by simp)
        exact .cons
          (by simp only [hv]; rfl)
          (ih fun Y hY => this Y (by simp [hY]))
  rw [fill_invR hc hX hn hv, chop_event_iff hl] at hs
  subst hs
  have := wfEv_invR_iff.mp (wf_event_iff.mp hw).2.2.1
  rw [SymTrace.events_base] at this
  exact ⟨_, this, by simp, rfl⟩

theorem invR_intro {sh : SymTrace} {σ : SymState} {f : String} {i : CId} {Xs : List LVar}
    {vs : List Val} (hl : sh.last? = some σ) (hX : ∀ X ∈ Xs, X ∉ σ.dom) (hn : Xs.Nodup)
    (hlen : Xs.length = vs.length) (hw : wf sh)
    (hr : sh.events.getLast? = some (.invEv f i vs)) (hp : .panicEv ∉ sh.events)
    : ∃ (s : SymTrace) (ρ : ConcrMap),
        ρ.isForTr (SymTrace.invREvX σ f i Xs)
        ∧ chop sh (ρ.fillTrace (SymTrace.invREvX σ f i Xs)) = some s
        ∧ wf s := by
  have hc := last_isConcrete hw hl
  have hz : (Xs.zip vs).map Prod.fst = Xs := List.map_fst_zip (by omega)
  let ρ : ConcrMap := ⟨(Xs.zip vs).toAssocList, by
    rw [AssocList.noDups_iff_nodup, List.toList_toAssocList]
    simpa [hz] using hn⟩
  have hρ : ∀ X v, ρ.find? X = some v ↔ (X, v) ∈ Xs.zip vs := by
    intro X v; rw [ConcrMap.find_no_dups]; simp [ρ]
  have hv : List.Forall₂ (fun X v => ρ.find? X = some v) Xs vs :=
    List.forall₂_iff_zip.mpr ⟨hlen, fun h => (hρ _ _).mpr h⟩
  have hdom : ∀ y, (∃ v, ρ.find? y = some v) ↔ y ∈ Xs := by
    intro y
    simp only [hρ]
    conv_rhs => rw [← hz]
    simp
  have hs := (SymState.isConcrete_iff σ).mp hc
  refine ⟨_, ρ, ?_, by rw [fill_invR hc hX hn hv, chop_event_iff hl], ?_⟩
  · simp only [ConcrMap.isForTr, SymTrace.invREvX, SymTrace.states, List.append_nil,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, ConcrMap.isFor_iff]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [hdom]
      exact iff_of_false (fun h => hX x h hx) (hs x)
    · rw [hdom, SymState.find?_introSymVars]
      by_cases h : x ∈ Xs
      · simp [h]
      · rw [ite_eq_right h]; exact iff_of_false h (hs x)
  · obtain ⟨h1, h2⟩ := SymState.insertAll_ok hlen hn hc hX
    refine wf_event_iff.mpr ⟨wf_base hw, ⟨hc, h1, by simp, h2⟩, ?_, ?_⟩
    · rw [wfEv_invR_iff, SymTrace.events_base]; exact hr
    · rwa [SymTrace.events_base]
