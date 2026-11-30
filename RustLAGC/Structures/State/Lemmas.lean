import RustLAGC.Data.AssocList
import RustLAGC.Structures.Value.Basic
import RustLAGC.Structures.Value.Lemmas
import RustLAGC.Structures.State.Basic

@[simp] theorem SymState.isConcrete_empty (σ : SymState) (h : σ = SymState.empty) : σ.isConcrete := by
  subst h
  rfl

@[simp] theorem SymState.find_noDups (σ : SymState) (x : LVar) (sv : SVal) : (σ.find? x = some sv) ↔ ((x, sv) ∈ σ.toList) := by
  simp only [SymState.find?, SymState.toList]
  exact σ.list.find?_eq_some_iff_mem σ.noDups x sv

theorem SymState.extends_iff (σ1 σ2 : SymState) :
    σ1.extends σ2 ↔ ∀ x sv, (x, sv) ∈ σ1.toList → (x, sv) ∈ σ2.toList := by
  simp only [SymState.extends, SymState.all, AssocList.all_eq, List.all_eq_true, beq_iff_eq,
    SymState.find_noDups, Prod.forall, SymState.toList]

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
  simp at h ⊢
  exact ⟨sym, h⟩

@[simp] theorem SymState.inSymb_isSym (σ : SymState) (x : LVar) (h : x ∈ σ.symb) : (x, sym) ∈ σ.toList := by
  simpa using h

-- Prop. 3.21
@[simp] theorem SymState.eqModR.refl (σ : SymState) (xs : List LVar) : σ.eqModR σ xs := by
  simp only [SymState.eqModR, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun _ hx _ => hx, fun _ hx _ => hx, fun _ _ _ => trivial,
    ⟨fun y => y, fun y => y, fun y => y, fun y => y⟩, by simp,
    fun _ hx hxs => ⟨hx, hxs, (renameOptVal_id _).symm⟩,
    fun _ hx hxs => ⟨hx, hxs, (renameOptVal_id _).symm⟩⟩

@[simp] theorem SymState.eqModR.symm (σ1 σ2 : SymState) (xs : List LVar) : σ1.eqModR σ2 xs → σ2.eqModR σ1 xs := by
  simp only [SymState.eqModR, List.all_eq_true, decide_eq_true_eq]
  rintro ⟨h1, h2, h3, r, hr, h4, h5⟩
  exact ⟨h2, h1, fun x hx hxs => (h3 x (h2 x hx hxs) hxs).symm, r.inv, r.inv_bij hr, h5, h4⟩

@[simp] theorem SymState.eqModR_trans (σ1 σ2 σ3 : SymState) (xs : List LVar) : σ1.eqModR σ2 xs ∧ σ2.eqModR σ3 xs → σ1.eqModR σ3 xs := by
  simp only [SymState.eqModR, List.all_eq_true, decide_eq_true_eq]
  rintro ⟨⟨a1, b1, c1, r1, hr1, d1, e1⟩, ⟨a2, b2, c2, r2, hr2, d2, e2⟩⟩
  refine ⟨fun x hx hxs => a2 x (a1 x hx hxs) hxs, fun x hx hxs => b1 x (b2 x hx hxs) hxs,
    fun x hx hxs => (c1 x hx hxs).trans (c2 x (a1 x hx hxs) hxs),
    r1.compose r2, Renaming.compose_bij r1 r2 hr1 hr2, fun x hx hxs => ?_, fun x hx hxs => ?_⟩
  · obtain ⟨m, n, e⟩ := d1 x hx hxs
    obtain ⟨m', n', e'⟩ := d2 _ m n
    exact ⟨m', n', by rw [e, e', renameOptVal_compose]; rfl⟩
  · obtain ⟨m, n, e⟩ := e2 x hx hxs
    obtain ⟨m', n', e'⟩ := e1 _ m n
    exact ⟨m', n', by rw [e, e', renameOptVal_compose]; rfl⟩

