import RustLAGC.Data.AssocList
import RustLAGC.Structures.Value.Basic
import RustLAGC.Structures.Value.Lemmas
import RustLAGC.Structures.State.Basic

@[simp]
theorem SymState.isConcrete_empty (σ : SymState) (h : σ = SymState.empty)
    : σ.isConcrete := by
  subst h
  rfl

@[simp]
theorem SymState.find_noDups (σ : SymState) (x : LVar) (sv : SVal)
    : (σ.find? x = some sv) ↔ ((x, sv) ∈ σ.toList) := by
  simp only [SymState.find?, SymState.toList]
  exact σ.list.find?_eq_some_iff_mem σ.noDups x sv

theorem SymState.extends_iff (σ1 σ2 : SymState)
    : σ1.extends σ2 ↔ ∀ x sv, (x, sv) ∈ σ2.toList → (x, sv) ∈ σ1.toList := by
  simp only [SymState.extends, SymState.all, AssocList.all_eq, List.all_eq_true,
    beq_iff_eq, SymState.find_noDups, Prod.forall, SymState.toList]

theorem SymState.list_find_noDups (σ : SymState) (x : LVar) (sv : SVal)
    : (σ.toList.find? (fun y => y.fst == x) = some (x, sv)) ↔ ((x, sv) ∈ σ.toList) :=
  σ.list.find?_toList_eq_some_iff_mem σ.noDups x sv

theorem SymState.list_find_noDups_unique (σ : SymState) (x y : LVar) (sv : SVal)
    (h : σ.toList.find? (fun y => y.fst == x) = some (y, sv))
    : y = x := by
  simpa using List.find?_some h

open SVal

@[simp]
theorem SymState.inSymb_inDom (σ : SymState) (x : LVar) (h : x ∈ σ.symb) : x ∈ σ.dom := by
  simp at h ⊢
  exact ⟨sym, h⟩

@[simp]
theorem SymState.inSymb_isSym (σ : SymState) (x : LVar) (h : x ∈ σ.symb)
    : (x, sym) ∈ σ.toList := by
  simpa using h

-- Prop. 3.21
@[simp]
theorem SymState.eqModR.refl (σ : SymState) (xs : List LVar) : σ.eqModR σ xs :=
  ⟨
    .id,
    by simp,
    fun _ _ => rfl,
    fun _ hx => ⟨hx, (renameOptVal_id _).symm⟩,
    fun _ hx => ⟨hx, (renameOptVal_id _).symm⟩
  ⟩

@[simp]
theorem SymState.eqModR.symm (σ1 σ2 : SymState) (xs : List LVar)
    : σ1.eqModR σ2 xs → σ2.eqModR σ1 xs := by
  rintro ⟨r, hr, hx, h1, h2⟩
  exact ⟨r.inv, r.inv_bij hr,
    fun x hxs => (congrArg r.varInv (hx x hxs)).symm.trans (hr.2.2.2.2.1 x), h2, h1⟩

@[simp]
theorem SymState.eqModR_trans (σ1 σ2 σ3 : SymState) (xs : List LVar)
    : σ1.eqModR σ2 xs ∧ σ2.eqModR σ3 xs → σ1.eqModR σ3 xs := by
  rintro ⟨⟨r1, hr1, hx1, d1, e1⟩, ⟨r2, hr2, hx2, d2, e2⟩⟩
  refine ⟨
    r1.compose r2,
    Renaming.compose_bij r1 r2 hr1 hr2,
    fun x hx => by simp [hx1 x hx, hx2 x hx],
    fun x hx => ?_,
    fun x hx => ?_
  ⟩
  · obtain ⟨m, e⟩ := d1 x hx
    obtain ⟨m', e'⟩ := d2 _ m
    exact ⟨m', by rw [e, e', renameOptVal_compose]; rfl⟩
  · obtain ⟨m, e⟩ := e2 x hx
    obtain ⟨m', e'⟩ := e1 _ m
    exact ⟨m', by rw [e, e', renameOptVal_compose]; rfl⟩

/-- Equal states define the same variables of `xs`, as required explicitly in Def. 3.20. -/
theorem SymState.eqModR.mem_dom_iff {σ1 σ2 : SymState} {xs : List LVar}
    (h : σ1.eqModR σ2 xs) {x : LVar} (hx : x ∈ xs)
    : x ∈ σ1.dom ↔ x ∈ σ2.dom := by
  obtain ⟨r, hr, hxs, h1, h2⟩ := h
  have hinv : r.varInv x = x := (congrArg r.varInv (hxs x hx)).symm.trans (hr.2.2.2.2.1 x)
  exact ⟨fun h => hxs x hx ▸ (h1 x h).1, fun h => hinv ▸ (h2 x h).1⟩
