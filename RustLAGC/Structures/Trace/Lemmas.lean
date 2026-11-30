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
  simp [*] at not_in_ρ
  let s : ∀ a : (LVar × SVal), ((!(ρ.list.toList).any fun x ↦ x.fst == a.fst) && decide (a.fst = x))= decide (a.fst = x) := by
    intro ⟨y, v'⟩
    simp [*]
    intro y_eq_x z v'' z_in_ρ h
    rw [h] at z_in_ρ
    rw [y_eq_x] at z_in_ρ
    let n := not_in_ρ v''
    contradiction
  simp [*]
  let h := SymState.list_find_noDups σ x (val v)
  simp [*, BEq.beq] at h
  simp [*]
  simpa using in_σ

@[simp] theorem ConcrMap.applyOnTraceElem_kindStaysSame (ρ : ConcrMap) (t : _root_.TraceElem) : (ρ.applyOnTraceElem t).isState = t.isState ∧ (ρ.applyOnTraceElem t).isEvent = t.isEvent := by
  simp [*]
  apply And.intro
  case left =>
    induction t with
    | state σ =>
      simp [*]
    | event ev =>
      simp [*]
  case right =>
    induction t with
    | state σ =>
      simp [*]
    | event ev =>
      simp [*]

theorem ConcrMap.isForTr_cons (ρ : ConcrMap) (t : _root_.TraceElem) (τ : SymTrace) (hFor : ρ.isForTr (t :: τ)) : ρ.isForTr τ := by
  simp [*] at *
  induction t with
  | state σ =>
    simp [*] at hFor
    exact hFor.right
  | event σ ev σ' =>
    simp [*] at *
    exact hFor.right.right

@[simp] theorem ConcrMap.applyOnTr_symb_isEmpty (ρ : ConcrMap) (τ : SymTrace) (hFor : ρ.isForTr τ) : (ρ.applyOnTrace τ).symb.isEmpty := by
  simp only [isForTr, List.all_eq_true] at hFor
  apply SymTrace.symb_isEmpty_of
  simp only [applyOnTrace, states_applyOnTrace, List.mem_map]
  rintro _ ⟨σ, hσ, rfl⟩
  exact ρ.applyOnState_isConcrete σ (hFor σ hσ)

theorem ConcrMap.applyOnTrace_allStatesAgree (ρ : ConcrMap) (τ : SymTrace) (hFor : ρ.isForTr τ) :
  (ρ.applyOnTrace τ).states.all (fun σ => σ.dom.all (fun x => σ.symb.contains x || ¬(ρ.applyOnTrace τ).symb.contains x)) := by
  simp [*]
  intro σ σ_in_ρ_τ x sv x_in_σ
  let concr := applyOnTr_symb_isEmpty ρ τ hFor
  simp [*] at concr
  let concr_σ := concr σ σ_in_ρ_τ x
  let not_sym : ¬((x, sym) ∈ σ.list.toList) := by
    intro h
    let c := concr_σ sym h
    simp [*] at c
  simp [*]
  intro σ' σ'_in_ρ_τ x_in_σ'
  apply concr σ' σ'_in_ρ_τ x sym x_in_σ'
  simp [*]

theorem ConcrMap.applyOnTrace_allEventVarsSym (ρ : ConcrMap) (τ : SymTrace) (hFor : ρ.isForTr τ) (hWF : τ.wellFormed) :
  (ρ.applyOnTrace τ).events.all (fun ev => ev.vars.all (fun x => (ρ.applyOnTrace τ).symb.contains x)) := by
  simp [*]
  intro t t_in_τ
  induction t with
  | state σ =>
    simp [*]
  | event σ1 ev σ2 =>
    simp [*]
    intro ep h1
    induction ep with
    | val => simp [*]
    | var x =>
      simp [*]
      let x_in_τ_symb : x ∈ τ.symb := by
        simp [*]
        simp [*] at hWF
        let h2 := hWF.right.left (TraceElem.event σ1 ev σ2)
        simp [*] at h2
        let h2 := h2 (EvPar.var x)
        simp [*] at h2
        exact h2
      let x_in_ρ_dom : x ∈ ρ.dom := by
        simp [*]
        simp [*] at x_in_τ_symb
        simp [*] at hFor
        let ⟨symb, ⟨⟨σ, ⟨σ_in_τ, h3⟩⟩, x_in_symb⟩⟩ := x_in_τ_symb
        let hFor := hFor σ
        simp [*] at hFor
        let h6 := hFor.left x (SVal.sym)
        simp [*] at h6
        let h7 : (x, sym) ∈ σ.toList := by
          let x_in_σ_symb : x ∈ σ.symb := by
            simp [*]
          apply SymState.inSymb_isSym
          simp [*]
        exact h6 (by simpa using h7)
      simp [*] at x_in_ρ_dom
      let ⟨v, hv⟩ := x_in_ρ_dom
      let h8 : ρ.toList.find? (fun y => y.fst == x) = some (x, v) := by
        let find := ConcrMap.list_find_noDups ρ x v
        simp [*] at find
        simp [*]
      simp [*] at h8
      simp [*]

theorem ConcrMap.applyOnTrace_allEventsSurrounded (ρ : ConcrMap) (τ : SymTrace) (hFor : ρ.isForTr τ) (es : τ.eventsSurroundedByFittingStates) :
  (ρ.applyOnTrace τ).eventsSurroundedByFittingStates := by
  induction τ with
  | nil => simp [*]
  | cons t τ' ih =>
    induction t with
    | state σ =>
      simp [ConcrMap.applyOnTrace, SymTrace.eventsSurroundedByFittingStates]
      simp [ConcrMap.isForTr] at hFor ih
      simp [SymTrace.eventsSurroundedByFittingStates] at es
      apply ih hFor.right es
    | event σ1 ev σ2 =>
      simp [*] at es
      simp [*]
      apply And.intro
      case left =>
        apply And.intro
        case left =>
          intro x v x_in_ρ
          let fc := ConcrMap.list_comp_find_noDups ρ x v
          simp [*] at fc
          simp [*]
        case right =>
          intro x sv x_in_σ2
          simp [*] at hFor
          let for_σ1 := hFor.left
          by_cases x_in_ρ : (∃ x_1, (x, x_1) ∈ ρ.list.toList)
          case pos =>
            simp [*]
          case neg =>
            simp [*]
            exists x
            induction sv with
            | sym =>
              simp [*]
              apply And.intro
              case left =>
                simp [*] at x_in_ρ
                intro x' v x'_in_ρ
                let x_in_ρ' := x_in_ρ v
                intro h
                simp [h] at x'_in_ρ
                contradiction
              case right =>
                let x_find_σ1 := es.left x sym x_in_σ2
                let ⟨c, ch⟩ := x_find_σ1
                let x_in_σ1 := SymState.list_find_noDups σ1 x sym
                let c_eq_x : c = x := by
                  apply SymState.list_find_noDups_unique σ1 x c sym ch
                rw [c_eq_x] at ch
                have ch' := x_in_σ1.mp ch
                simp [*] at x_in_ρ
                let for' := for_σ1.left x sym ch'
                simp [*] at for'
            | val v =>
              simp [*]
              simp [*] at x_in_ρ
              let fc := ConcrMap.list_comp_find_noDups ρ x v
              simp only [ConcrMap.toList] at fc
              rw [fc]
              let x_in_ρ' := x_in_ρ v
              simp [*]
              apply And.intro
              case left =>
                intro x' v' x'_in_ρ h
                rw [h] at x'_in_ρ
                let xv'_in_ρ := x_in_ρ v'
                contradiction
              case right =>
                let x_find_σ1 := es.left x (val v) x_in_σ2
                let ⟨c, ch⟩ := x_find_σ1
                let x_in_σ1 := SymState.list_find_noDups σ1 x (val v)
                let c_eq_x : c = x := by
                  apply SymState.list_find_noDups_unique σ1 x c (val v) ch
                rw [c_eq_x] at ch
                apply ConcrMap.applyOnState_not_in_ρ
                · simpa using x_in_ρ
                · exact x_in_σ1.mp ch
      case right =>
        simp [ConcrMap.isForTr] at hFor ih
        apply ih hFor.right.right es.right

-- Prop. 2.12.
@[simp] theorem ConcrMap.applyOnTrace_isConcrete (ρ : ConcrMap) (τ : SymTrace) (hFor : ρ.isForTr τ) (hWF : τ.wellFormed) : (ρ.applyOnTrace τ).isConcrete := by
  simp [*]
  apply And.intro
  case left =>
    apply And.intro
    case left =>
      let h1 := ConcrMap.applyOnTrace_allStatesAgree ρ τ hFor
      simp [*] at h1
      intro σ h2
      let h1' := h1 σ
      simp [*] at h1'
      exact h1'
    case right =>
      apply And.intro
      case left =>
        intro t h1
        let h2 := ConcrMap.applyOnTrace_allEventVarsSym ρ τ hFor hWF
        simp [*] at h2
        let h2' := h2 t
        simp [*] at h2'
        simp [*]
      case right =>
        simp at hWF
        let h1 := ConcrMap.applyOnTrace_allEventsSurrounded ρ τ hFor hWF.right.right
        simp [*] at h1
        simp [*]
  case right =>
    intro σ σ_in_ρ_τ x sv x_in_σ
    let concr := ConcrMap.applyOnTr_symb_isEmpty ρ τ hFor
    simp [*] at concr
    apply concr σ σ_in_ρ_τ x sv x_in_σ
