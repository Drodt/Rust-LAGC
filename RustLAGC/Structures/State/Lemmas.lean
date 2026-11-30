import RustLAGC.Data.AssocList
import RustLAGC.Structures.Value.Basic
import RustLAGC.Structures.Value.Lemmas
import RustLAGC.Structures.State.Basic

@[simp] theorem SymState.isConcrete_empty (σ : SymState) (h : σ = SymState.empty) : σ.isConcrete := by
  simp [SymState.isConcrete, SymState.symb]
  have hl : σ.toList = [] := by simp [*]
  simp [*]

@[simp] theorem SymState.find_noDups (σ : SymState) (x : LVar) (sv : SVal) : (σ.find? x = some sv) ↔ ((x, sv) ∈ σ.toList) := by
  simp only [SymState.find?, SymState.toList]
  exact σ.list.find?_eq_some_iff_mem σ.noDups x sv

theorem SymState.list_find_noDups (σ : SymState) (x : LVar) (sv : SVal) : (σ.toList.find? (fun y => y.fst == x) = some (x, sv)) ↔ ((x, sv) ∈ σ.toList) := by
  rw [← SymState.find_noDups]
  simp only [SymState.find?, SymState.toList, AssocList.find?_eq]
  constructor
  · intro h
    simp [h]
  · intro h
    obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp h
    have hpx : p.fst = x := by simpa using List.find?_some hp
    obtain ⟨px, pv⟩ := p
    simp_all

theorem SymState.list_find_noDups_unique (σ : SymState) (x y : LVar) (sv : SVal) (h : σ.toList.find? (fun y => y.fst == x) = some (y, sv)) : y = x := by
  simpa using List.find?_some h

open SVal

@[simp] theorem SymState.inSymb_inDom (σ : SymState) (x : LVar) (h : x ∈ σ.symb) : x ∈ σ.dom := by
  simp [*] at h
  simp [*]
  exists sym

@[simp] theorem SymState.inSymb_isSym (σ : SymState) (x : LVar) (h : x ∈ σ.symb) : (x, sym) ∈ σ.toList := by
  simp [*] at h
  exact h

-- Prop. 3.21
@[simp] theorem SymState.eqModR.refl (σ : SymState) (xs : List LVar) : σ.eqModR σ xs := by
  simp [*]
  apply And.intro
  case left =>
    intro x sv x_in_σ
    apply Or.inr
    exists sv
  case right =>
    exists Renaming.mk (fun y => y) (fun y => y) (fun y => y) (fun y => y)
    apply And.intro
    case left =>
      simp [*]
    case right =>
      apply And.intro
      case left =>
        intro x1 sv1 x1_in_σ x1_not_in_xs
        simp [*]
        refine ⟨⟨sv1, x1_in_σ⟩, ?_⟩
        generalize Option.map _ _ = o
        rcases o with _ | _ | v <;> simp [Val.rename_id]
      case right =>
        intro x sv x_in_σ x_not_in_xs
        simp [*]
        refine ⟨⟨sv, x_in_σ⟩, ?_⟩
        generalize Option.map _ _ = o
        rcases o with _ | _ | v <;> simp [Val.rename_id]

@[simp] theorem SymState.eqModR.symm (σ1 σ2 : SymState) (xs : List LVar) : σ1.eqModR σ2 xs → σ2.eqModR σ1 xs := by
  simp [*]
  intro h1 h2 h3 r h4 h5 h6 h7 h8 h9 h10 h11
  apply And.intro
  case left =>
    intro x sv x_in_σ2
    apply h2 x sv x_in_σ2
  case right =>
    apply And.intro
    case left =>
      intro x sv x_in_σ1
      apply h1 x sv x_in_σ1
    case right =>
      apply And.intro
      case left =>
        intro x sv x_in_σ2 x_in_xs
        let x_in_σ1 : ∃ sv' : SVal, (x, sv') ∈ σ1.toList := by
          let h2' := h2 x sv x_in_σ2
          simp [*] at h2'
          exact h2'
        let ⟨sv', h⟩ := x_in_σ1
        let h3' := h3 x sv' h x_in_xs
        simp [*]
      case right =>
        exists r.inv
        let r_bij : r.bijective := by
          simp [*]
          apply And.intro
          case left => exact h4
          case right => exact h6
        let inv_bij := Renaming.inv_bij r r_bij
        apply And.intro
        case left =>
          simp [*] at inv_bij
          exact inv_bij
        case right =>
          apply And.intro
          case left =>
            intro x sv x_in_σ2 x_not_in_xs
            let h11' := h11 x sv x_in_σ2 x_not_in_xs
            simp [*] at h11'
            simp [*]
          case right =>
            intro x sv x_in_σ1 x_not_in_xs
            simp [*]
            let h10' := h10 x sv x_in_σ1 x_not_in_xs
            simp [*]

@[simp] theorem SymState.eqModR_trans (σ1 σ2 σ3 : SymState) (xs : List LVar) : σ1.eqModR σ2 xs ∧ σ2.eqModR σ3 xs → σ1.eqModR σ3 xs := by
  intro ⟨h1, h2⟩
  simp [*]
  apply And.intro
  case left =>
    intro x sv x_in_σ1
    simp [SymState.eqModR] at h1 h2
    let h1' := h1.left x sv x_in_σ1
    apply Or.by_cases h1'
    intro x_not_in_xs
    apply Or.inl x_not_in_xs
    intro ⟨sv', x_in_σ2⟩
    let h2' := h2.left x sv' x_in_σ2
    apply Or.by_cases h2'
    intro x_not_in_xs
    apply Or.inl x_not_in_xs
    intro x_in_σ3
    apply Or.inr x_in_σ3
  case right =>
    apply And.intro
    case left =>
      intro x sv x_in_σ3
      simp [SymState.eqModR] at h1 h2
      let h2' := h2.right.left x sv x_in_σ3
      apply Or.by_cases h2'
      intro x_not_in_xs
      apply Or.inl x_not_in_xs
      intro ⟨sv', x_in_σ2⟩
      let h1' := h1.right.left x sv' x_in_σ2
      apply Or.by_cases h1'
      intro x_not_in_xs
      apply Or.inl x_not_in_xs
      intro x_in_σ1
      apply Or.inr x_in_σ1
    case right =>
      apply And.intro
      case left =>
        intro x sv x_in_σ1 x_in_xs
        simp [SymState.eqModR] at h1 h2
        let h1' := h1.right.right.left x sv x_in_σ1 x_in_xs
        rw [h1']
        let ⟨sv', x_in_σ2⟩ : ∃ sv', (x, sv') ∈ σ2.toList := by
          let h1'' := h1.left x sv x_in_σ1
          simp [*] at h1''
          exact h1''
        apply h2.right.right.left x sv' x_in_σ2 x_in_xs
      case right =>
        simp [SymState.eqModR] at h1 h2
        let ⟨r1, h1'⟩ := h1.right.right.right
        let ⟨r2, h2'⟩ := h2.right.right.right
        exists r1.compose r2
        apply And.intro
        case left =>
          simp [*]
          apply And.intro
          case left =>
            intro a b h
            let r2_inj := h2'.left.left (r1.var a) (r1.var b) h
            apply h1'.left.left a b r2_inj
          case right =>
            apply And.intro
            case left =>
              intro b
              let ⟨a1, r1_surj⟩ := h2'.left.right.left b
              let ⟨a2, r2_surj⟩ := h1'.left.right.left a1
              rw [← r2_surj] at r1_surj
              exists a2
            case right =>
              apply And.intro
              case left =>
                intro a b h
                let r1_inj := h2'.left.right.right.left (r1.borrow a) (r1.borrow b) h
                apply h1'.left.right.right.left a b r1_inj
              case right =>
                intro b
                let ⟨a1, r1_surj⟩ := h2'.left.right.right.right.left b
                let ⟨a2, r2_surj⟩ := h1'.left.right.right.right.left a1
                rw [← r2_surj] at r1_surj
                exists a2
        case right =>
          apply And.intro
          case left =>
            intro x sv x_in_σ1 x_not_in_xs
            let h1'' := h1'.right.left x sv x_in_σ1 x_not_in_xs
            apply And.intro
            case left =>
              simp [*]
              let ⟨sv', r1x_in_σ2⟩ := h1''.left
              let h2'' := h2'.right.left (r1.var x) sv' r1x_in_σ2 h1''.right.left
              exact h2''.left
            case right =>
              apply And.intro
              case left =>
                simp [*]
                let ⟨sv', r1x_in_σ2⟩ := h1''.left
                let h2'' := h2'.right.left (r1.var x) sv' r1x_in_σ2 h1''.right.left
                exact h2''.right.left
              case right =>
                rw [h1''.right.right]
                simp [*] at h1''
                let ⟨sv', r1x_in_σ2⟩ := h1''.left
                let h2'' := h2'.right.left (r1.var x) sv' r1x_in_σ2 h1''.right.left
                rw [h2''.right.right]
                simp [*]
                let ⟨sv'', r2r1x_in_σ3⟩ := h2''.left
                let find_σ3_sv'' : σ3.toList.find? (fun l => l.fst == (r2.var (r1.var x))) = some ((r2.var (r1.var x)), sv'') := by
                  let find := SymState.list_find_noDups σ3 (r2.var (r1.var x)) sv''
                  simp [*] at find
                  exact find
                simp [*] at find_σ3_sv''
                simp [*]
                induction sv'' with
                | sym => simp [*]
                | val v =>
                  simp [*, Val.rename_compose]
          case right =>
            intro x sv x_in_σ3 x_not_in_xs
            let h2'' := h2'.right.right x sv x_in_σ3 x_not_in_xs
            apply And.intro
            case left =>
              simp [*]
              let ⟨sv', r2x_in_σ2⟩ := h2''.left
              let h1'' := h1'.right.right (r2.varInv x) sv' r2x_in_σ2 h2''.right.left
              exact h1''.left
            case right =>
              rw [h2''.right.right]
              simp [*] at h2''
              apply And.intro
              case left =>
                simp [*]
                let ⟨sv', r2x_in_σ2⟩ := h2''.left
                let h1'' := h1'.right.right (r2.varInv x) sv' r2x_in_σ2 h2''.right.left
                exact h1''.right.left
              case right =>
                let ⟨sv', r2x_in_σ2⟩ := h2''.left
                let h1'' := h1'.right.right (r2.varInv x) sv' r2x_in_σ2 h2''.right.left
                rw [h1''.right.right]
                simp [*]
                let ⟨sv'', r1r2x_in_σ3⟩ := h1''.left
                let find_σ1_sv'' : σ1.toList.find? (fun l => l.fst == (r1.varInv (r2.varInv x))) = some ((r1.varInv (r2.varInv x)), sv'') := by
                  let find := SymState.list_find_noDups σ1 (r1.varInv (r2.varInv x)) sv''
                  simp [*] at find
                  exact find
                simp [*] at find_σ1_sv''
                simp [*]
                induction sv'' with
                | sym => simp [*]
                | val v =>
                  simp [*, Val.rename_compose]
