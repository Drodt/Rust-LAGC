import RustLAGC.Eval.AlphaStep

/-!
  Every rule of `eval` has related results on related expressions and states, for all choices of fresh
  names (`eval_rel`), and a result on one side has a counterpart on the other side. Used for the proof
  of Lemma 3.23, (54).
-/

/-- Two expressions are equal up to names. -/
abbrev ERel (A : LVar → LVar → Prop) (B : BId → BId → Prop) (C : CId → CId → Prop)
    (e e' : RExp)
    : Prop :=
  Alpha (ValRel A B) C A (.e e) (.e e')

/--
  Two results of `eval` for the states `σ` and `σ'` are related. There is one case for each kind of
  step; the relation of the names is extended by the fresh names that the step picks. Rule (32) keeps the
  relation, because the result can still refer to the dropped variables.
-/
inductive ResRel (A : LVar → LVar → Prop) (B : BId → BId → Prop) (C : CId → CId → Prop)
    (σ σ' : SymState) (used used' : Used)
    : ContTr → ContTr → Prop where
  | silent (h : ERel A B C m m')
    : ResRel A B C σ σ' used used' ([.state σ], ⟨m⟩) ([.state σ'], ⟨m'⟩)
  | borrow (hb : σ.containsBId b = false ∧ used.bid b = false)
    (hb' : σ'.containsBId b' = false ∧ used'.bid b' = false)
    (h : ERel A (upd B b b') C m m')
    : ResRel A B C σ σ' used used' ([.state σ], ⟨m⟩) ([.state σ'], ⟨m'⟩)
  | update (hA : Inj A') (hAA : ∀ u v, A u v → A' u v) (hσ : StRel A' B τ τ')
    (hd : ∀ u v, A' u v → A u v ∨ u ∈ τ.dom ∧ v ∈ τ'.dom)
    (hc : σ.isConcrete → τ.isConcrete) (hc' : σ'.isConcrete → τ'.isConcrete)
    (h : ERel A' B C m m')
    : ResRel A B C σ σ' used used' ([.state σ, .state τ], ⟨m⟩)
        ([.state σ', .state τ'], ⟨m'⟩)
  | panic (h : ERel A B C m m')
    : ResRel A B C σ σ' used used' ([.event σ .panicEv σ], ⟨m⟩)
        ([.event σ' .panicEv σ'], ⟨m'⟩)
  | ret (hv : ValRel A B v v') (h : ERel A B C m m')
    : ResRel A B C σ σ' used used'
        ([.event σ (.retEv v) σ], ⟨m⟩) ([.event σ' (.retEv v') σ'], ⟨m'⟩)
  | inv (hv : List.Forall₂ (ValRel A B) vs vs')
    (h : ∀ C' : CId → CId → Prop, (∀ i j, C i j → C' i j) → C' i i' → ERel A B C' m m')
    : ResRel A B C σ σ' used used'
        ([.event σ (.invEv foo i vs) σ], ⟨m⟩) ([.event σ' (.invEv foo i' vs') σ'], ⟨m'⟩)
  | comp (hC : C i i') (hX : X ∉ σ.dom ∧ used.var X = false)
    (hX' : X' ∉ σ'.dom ∧ used'.var X' = false)
    (h : ERel (upd A X X') B C m m')
    : ResRel A B C σ σ' used used' (SymTrace.compREvX σ i X, ⟨m⟩)
        (SymTrace.compREvX σ' i' X', ⟨m'⟩)

/-- If the continuation trace invokes a function, then with the call identifier `i₀`. -/
def InvId (i₀ : CId) (c : ContTr) : Prop :=
  ∀ σ foo i vs τ, .event σ (.invEv foo i vs) τ ∈ c.1 → i = i₀

/-- Every element of `T` has a counterpart in `T'`, and is related to all elements of `T'`. -/
def SetRel (A : LVar → LVar → Prop) (B : BId → BId → Prop) (C : CId → CId → Prop)
    (σ σ' : SymState) (used used' : Used) (T T' : Set ContTr)
    : Prop :=
  ∀ c ∈ T, (∀ i₀, ∃ c' ∈ T', InvId i₀ c') ∧ ∀ c' ∈ T', ResRel A B C σ σ' used used' c c'

section
variable {A : LVar → LVar → Prop} {B : BId → BId → Prop} {C : CId → CId → Prop}
  {σ σ' : SymState} {used used' : Used}

theorem SetRel.empty {T'} : SetRel A B C σ σ' used used' ∅ T' := fun _ h => h.elim

theorem SetRel.single {c c' : ContTr} (h : ResRel A B C σ σ' used used' c c')
    (hi : ∀ σ foo i vs τ, .event σ (.invEv foo i vs) τ ∉ c'.1)
    : SetRel A B C σ σ' used used' {c} {c'} := by
  rintro _ rfl
  exact ⟨
    fun i₀ => ⟨c', rfl, fun σ foo i vs τ h => absurd h (hi σ foo i vs τ)⟩,
    by rintro _ rfl; exact h
  ⟩

theorem SetRel.silent {m m' : RExp} (h : ERel A B C m m')
    : SetRel A B C σ σ' used used' {(SymTrace.singleton σ, ⟨m⟩)}
        {(SymTrace.singleton σ', ⟨m'⟩)} :=
  .single (.silent h) (by simp)

/-! ### Fresh names -/

theorem exists_fresh (L : List LVar) (n : Nat)
    : ∃ Xs : List LVar, Xs.length = n ∧ Xs.Nodup ∧ ∀ X ∈ Xs, X ∉ L := by
  have one : ∀ L : List LVar, ∃ X, X ∉ L := by
    intro L
    suffices ∀ L : List LVar, ∃ n, ∀ X ∈ L, X.length < n by
      obtain ⟨n, hn⟩ := this L
      refine ⟨String.ofList (List.replicate n 'a'), fun h => ?_⟩
      have := hn _ h
      simp at this
    intro L
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons X L ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨
          X.length + n + 1,
          by simp; refine ⟨by omega, fun Y hY => ?_⟩; have := hn Y hY; omega
        ⟩
  induction n with
  | zero => exact ⟨[], rfl, by simp, by simp⟩
  | succ n ih =>
      obtain ⟨Xs, h1, h2, h3⟩ := ih
      obtain ⟨X, hX⟩ := one (Xs ++ L)
      simp at hX
      exact ⟨X :: Xs, by simp [h1], by simp [h2, hX.1], by simp [hX.2]; exact h3⟩

/-! ### Match -/

theorem Val.hasRef_beq_iff (hA : Inj A) (hB : Inj B) {u v w : Val} (hu : u.hasRef = false)
    (h : ValRel A B v w)
    : (u == v) = (u == w) := by
  have := h.eq_source_iff hA hB hu
  by_cases h1 : u = v
  · rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr (this.mp h1)]
  · rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr fun h => h1 (this.mpr h)]

theorem patMatch_isSome (hA : Inj A) (hB : Inj B) {v w : Val} (h : ValRel A B v w)
    (p : RPat) (hp : p.isSource) (σ σ' : SymState)
    : (patMatch p σ v).isSome = (patMatch p σ' w).isSome := by
  induction p with
  | wild | pv => rfl
  | v u =>
      simp only [patMatch, Val.hasRef_beq_iff hA hB (by simpa using hp) h]
      split <;> rfl
  | or p1 p2 ih1 ih2 =>
      simp only [RPat.isSource, Bool.and_eq_true] at hp
      simp only [patMatch, Option.isSome_or, ih1 hp.1, ih2 hp.2]

/-- As a pattern has no subpatterns except for alternatives, it binds at most one variable. -/
theorem RPat.vars_cases (p : RPat) (hp : p.altsAgree)
    : p.vars = [] ∨ ∃ x xs, p.vars = x :: xs ∧ ∀ y ∈ xs, y = x := by
  induction p with
  | wild | v => exact .inl rfl
  | pv x => exact .inr ⟨x, [], rfl, by simp⟩
  | or p1 p2 ih1 ih2 =>
      simp only [RPat.altsAgree, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        at hp
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
      simp only [RPat.vars]
      rcases ih1 h1 with h | ⟨x, xs, h, hx⟩
      · rw [h] at h4 ⊢
        refine .inl ?_
        rcases h5 : p2.vars with _ | ⟨y, ys⟩
        · rfl
        · have := h4 y (by simp [h5]); simp at this
      · rw [h] at h4 ⊢
        exact .inr ⟨x, xs ++ p2.vars, rfl, by simp at h4 ⊢; grind⟩

theorem patMatch_noVars (p : RPat) (hp : p.vars = []) {σ τ : SymState} {v : Val}
    (h : patMatch p σ v = some τ)
    : τ = σ := by
  induction p with
  | wild => simpa using h.symm
  | v u => simp only [patMatch] at h; split at h <;> simp_all
  | pv x => simp at hp
  | or p1 p2 ih1 ih2 =>
      simp only [RPat.vars, List.append_eq_nil_iff] at hp
      simp only [patMatch, Option.or_eq_some_iff] at h
      rcases h with h | ⟨_, h⟩
      · exact ih1 hp.1 h
      · exact ih2 hp.2 h

theorem patMatch_oneVar (p : RPat) (hp : p.altsAgree) {x X : LVar}
    (hv : ∀ y ∈ p.vars, y = x) (hne : p.vars ≠ []) (l : List (LVar × LVar))
    (hl : ∀ q ∈ l, q.1 = x) (hX : X ≠ x) (σ : SymState) (v : Val)
    : patMatch (p.renameAll ((x, X) :: l)) σ v = some (σ.insert X (.val v))
      ∧ (p.renameAll ((x, X) :: l)).vars = p.vars.map fun _ => X := by
  have h1
      : ∀ (p : RPat) (l : List (LVar × LVar)),
          (∀ q ∈ l, q.1 = x) → x ∉ p.vars → p.renameAll l = p := by
    intro p l hl hx
    induction l with
    | nil => rfl
    | cons q l ih =>
        have : p.rename q.1 q.2 = p := by
          rw [hl q (by simp)]
          clear * - hx
          induction p <;> simp_all
          grind
        simp only [RPat.renameAll, List.foldl_cons, this]
        exact ih fun q hq => hl q (by simp [hq])
  have h2 : p.renameAll ((x, X) :: l) = p.rename x X := by
    simp only [RPat.renameAll, List.foldl_cons]
    refine h1 _ l hl ?_
    clear * - hX
    induction p <;> simp_all
    split <;> simp_all <;> grind
  rw [h2]
  clear h2 h1 hl
  constructor
  swap
  · clear * - hv
    induction p with
    | wild | v => rfl
    | pv y => simp [hv y (by simp)]
    | or p1 p2 ih1 ih2 =>
        simp only [RPat.vars, List.mem_append] at hv
        simp only [RPat.rename, RPat.vars, List.map_append,
          ih1 fun y hy => hv y (.inl hy), ih2 fun y hy => hv y (.inr hy)]
  induction p with
  | wild | v => simp at hne
  | pv y => obtain rfl := hv y (by simp); simp [-SymState.insert]
  | or p1 p2 ih1 ih2 =>
      simp only [RPat.altsAgree, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        at hp
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
      have : p1.vars ≠ [] := by
        intro h; rw [h] at h4
        rcases h5 : p2.vars with _ | ⟨y, ys⟩
        · simp [h, h5] at hne
        · have := h4 y (by simp [h5]); simp at this
      simp only [RPat.rename, patMatch, ih1 h1 (fun y hy => hv y (by simp [hy])) this,
        Option.some_or]

theorem SymState.isConcrete_iff (σ : SymState)
    : σ.isConcrete ↔ ∀ x, σ.find? x ≠ some .sym := by
  simp only [SymState.isConcrete, SymState.symb, List.isEmpty_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, beq_iff_eq, Prod.forall, ne_eq, SymState.find_noDups, SymState.toList]
  constructor
  · exact fun h x hx => h x _ hx rfl
  · rintro h x _ hx rfl; exact h x hx

theorem SymState.removeAll_isConcrete {σ : SymState} (xs : List LVar) (h : σ.isConcrete)
    : (σ.removeAll xs).isConcrete := by
  rw [SymState.isConcrete_iff] at h ⊢
  intro x hx
  have h1 := (SymState.find_noDups _ _ _).mp hx
  simp only [SymState.removeAll, SymState.toList, List.toList_toAssocList,
    List.mem_filter]
    at h1
  exact h x ((SymState.find_noDups _ _ _).mpr h1.1)

theorem SymState.insert_isConcrete (x : LVar) (v : Val) (h : σ.isConcrete)
    : (σ.insert x (.val v)).isConcrete := by
  rw [SymState.isConcrete_iff] at h ⊢
  intro y
  rw [SymState.find?_insert]
  split
  · simp
  · exact h y

theorem renVar_const {x X : LVar} (l : List (LVar × LVar)) (hl : ∀ q ∈ l, q.1 = x)
    (hX : X ≠ x) (u : LVar)
    : renVar ((x, X) :: l) u = if u = x then X else u := by
  have : ∀ w, w ≠ x → renVar l w = w := by
    intro w hw
    induction l with
    | nil => rfl
    | cons q l ih =>
        have h1 := hl q (by simp)
        simp only [renVar, List.foldl_cons, h1, ite_eq_right hw]
        exact ih fun q hq => hl q (by simp [hq])
  show renVar l (if u = x then X else u) = _
  split
  · exact this X hX
  · exact this u ‹_›

theorem mem_zip_fst {xs Xs : List LVar} {q : LVar × LVar} (h : q ∈ xs.zip Xs)
    : q.1 ∈ xs :=
  (List.of_mem_zip h).1

/-- The names that a fresh variable adds to the relation are in the new states. -/
theorem upd_dom {X Y : LVar} {s s' : SVal}
    : ∀ u v,
        upd A X Y u v → A u v ∨ u ∈ (σ.insert X s).dom ∧ v ∈ (σ'.insert Y s').dom := by
  rintro u v (⟨rfl, rfl⟩ | ⟨_, _, h⟩)
  · exact .inr ⟨SymState.dom_insert.mpr (.inl rfl), SymState.dom_insert.mpr (.inl rfl)⟩
  · exact .inl h

theorem matchArm_rel (hA : Inj A) (hB : Inj B) (hσ : StRel A B σ σ')
    (hU : ∀ u v, A u v → used.var u ∧ used'.var v)
    (hL : ∃ L : List LVar, ∀ x, used'.var x → x ∈ L) {pat : RPat} {v w : Val}
    {e e' : RExp} (hs : pat.isSource) (ha : pat.altsAgree) (hv : ValRel A B v w)
    (h : Alpha (ValRel A B) C (updSame A pat.vars) (.e e) (.e e'))
    : SetRel A B C σ σ' used used' (matchArm σ v pat e used)
        (matchArm σ' w pat e' used') := by
  have hl₀ : ∀ {X}, used.var X = false → ∀ v, ¬ A X v := fun h v hv => by
    rw [(hU _ v hv).1] at h; cases h
  have hr₀ : ∀ {Y}, used'.var Y = false → ∀ u, ¬ A u Y := fun h u hu => by
    rw [(hU u _ hu).2] at h; cases h
  rintro _ ⟨Xs, τ, hlen, hfr, hnd, hm, rfl⟩
  rcases pat.vars_cases ha with hp | ⟨x, xs, hp, hx⟩
  · have nil : ∀ Ys : List LVar, Ys.length = pat.vars.length → Ys = [] := by
      intro Ys h; rw [hp] at h; exact List.length_eq_zero_iff.mp h
    obtain rfl := nil Xs hlen
    simp only [hp, List.zip_nil_left, RPat.renameAll, List.foldl_nil, RExp.renameAll]
      at hm ⊢
    obtain rfl := patMatch_noVars pat hp hm
    constructor
    · intro i₀
      have := patMatch_isSome hA hB hv pat hs τ σ'
      rw [hm, Option.isSome_some, eq_comm, Option.isSome_iff_exists] at this
      obtain ⟨τ', hm'⟩ := this
      exact ⟨_, ⟨[], τ', by simp [hp], by simp, by simp, by simpa [hp] using hm', rfl⟩,
        by simp [InvId]⟩
    · rintro _ ⟨Xs', τ', hlen', hfr', hnd', hm', rfl⟩
      obtain rfl := nil Xs' hlen'
      simp only [hp, List.zip_nil_left, RPat.renameAll, List.foldl_nil, RExp.renameAll]
        at hm' ⊢
      obtain rfl := patMatch_noVars pat hp hm'
      refine .update hA (fun _ _ h => h) hσ (fun _ _ h => .inl h) id id
        (.block (by simp) (h.mono ?_ (fun _ _ h => h) fun _ _ h _ _ => h))
      rw [hp]; unfold updSame; simp
  · have hne : pat.vars ≠ [] := by simp [hp]
    have hall : ∀ y ∈ pat.vars, y = x := by simp [hp]; exact hx
    have cons
        : ∀ Ys : List LVar, Ys.length = pat.vars.length → ∃ Y Ys', Ys = Y :: Ys' := by
      intro Ys h; rw [hp] at h
      cases Ys with
      | nil => simp at h
      | cons Y Ys' => exact ⟨Y, Ys', rfl⟩
    have hz : ∀ Ys, ∀ q ∈ xs.zip Ys, q.1 = x := fun Ys q hq => hx _ (mem_zip_fst hq)
    constructor
    · intro i₀
      obtain ⟨L, hL⟩ := hL
      obtain ⟨Ys, hl, hn, hY⟩ := exists_fresh (σ'.dom ++ pat.vars ++ e'.declVars ++ L) pat.vars.length
      obtain ⟨Y, Ys', rfl⟩ := cons Ys hl
      refine ⟨_, ⟨Y :: Ys', σ'.insert Y (.val w), hl, ?_, hn, ?_, rfl⟩, by simp [InvId]⟩
      · intro X hX; have := hY X hX; simp only [List.mem_append, not_or] at this
        exact ⟨this.1.1.1, this.1.1.2, this.1.2, Bool.eq_false_iff.mpr (this.2 ∘ hL X)⟩
      · have : Y ≠ x := by rintro rfl; have := hY Y (by simp); simp [hp] at this
        conv_lhs => rw [show pat.vars.zip (Y :: Ys') = (x, Y) :: xs.zip Ys' by rw [hp]; rfl]
        exact (patMatch_oneVar pat ha hall hne _ (hz _) this σ' w).1
    · rintro _ ⟨Xs', τ', hlen', hfr', hnd', hm', rfl⟩
      obtain ⟨X, Xs, rfl⟩ := cons Xs hlen
      obtain ⟨Y, Ys, rfl⟩ := cons Xs' hlen'
      have hX := hfr X (by simp)
      have hY := hfr' Y (by simp)
      have hXx : X ≠ x := by rintro rfl; exact hX.2.1 (by simp [hp])
      have hYx : Y ≠ x := by rintro rfl; exact hY.2.1 (by simp [hp])
      have e1 : pat.vars.zip (X :: Xs) = (x, X) :: xs.zip Xs := by rw [hp]; rfl
      have e2 : pat.vars.zip (Y :: Ys) = (x, Y) :: xs.zip Ys := by rw [hp]; rfl
      have e3 := (patMatch_oneVar pat ha hall hne _ (hz Xs) hXx σ v).2
      have e4 := (patMatch_oneVar pat ha hall hne _ (hz Ys) hYx σ' w).2
      rw [e1, (patMatch_oneVar pat ha hall hne _ (hz _) hXx _ _).1] at hm
      rw [e2, (patMatch_oneVar pat ha hall hne _ (hz _) hYx _ _).1] at hm'
      cases hm; cases hm'
      have hup := upd_of_fresh (R := A) (hl₀ hX.2.2.2) (hr₀ hY.2.2.2)
      refine .update (hA.upd X Y) hup (hσ.insert_fresh (hl₀ hX.2.2.2) (hr₀ hY.2.2.2) hv)
        upd_dom (SymState.insert_isConcrete X v) (SymState.insert_isConcrete Y w) ?_
      have h' := h.mono (fun _ _ h => h) (C' := C) (fun _ _ h => h)
        (V' := ValRel (upd A X Y) B) fun _ _ h _ _ => h.mono hup fun _ _ h _ _ => h
      have snd : ∀ Zs : List LVar, Zs.length = pat.vars.length →
          (pat.vars.zip Zs).map Prod.snd = Zs := fun Zs h => List.map_snd_zip (by omega)
      refine .block ?_ ?_
      · rw [e1, e2, e3, e4]
        generalize pat.vars = l
        induction l with
        | nil => exact .nil
        | cons _ _ ih => exact .cons (.inl ⟨rfl, rfl⟩) ih
      refine h'.renameAll_both ?_ ?_ ?_ (by rwa [snd _ hlen]) (by rwa [snd _ hlen'])
      · intro u v huv
        rw [e1, e2, renVar_const _ (hz _) hXx, renVar_const _ (hz _) hYx]
        rcases huv with ⟨rfl, hu⟩ | ⟨h1, h2, h3⟩
        · rw [hall u hu]; simp [upd]
        · rw [hp] at h1 h2
          rw [ite_eq_right (by rintro rfl; simp at h1),
            ite_eq_right (by rintro rfl; simp at h2)]
          exact hup u v h3
      · rw [snd _ hlen]
        refine fun Z hZ => ⟨fun u v huv e => ?_, (hfr Z hZ).2.2.1⟩
        rcases huv with ⟨rfl, hu⟩ | ⟨h1, h2, h3⟩
        · exact (hfr Z hZ).2.1 (e ▸ hu)
        · exact hl₀ (hfr Z hZ).2.2.2 v (e ▸ h3)
      · rw [snd _ hlen']
        refine fun Z hZ => ⟨fun u v huv e => ?_, (hfr' Z hZ).2.2.1⟩
        rcases huv with ⟨rfl, hu⟩ | ⟨h1, h2, h3⟩
        · exact (hfr' Z hZ).2.1 (e ▸ hu)
        · exact hr₀ (hfr' Z hZ).2.2.2 u (e ▸ h3)

/-! ### All rules -/

theorem Alpha.value_cases {V C R} {e e' : RExp} (h : Alpha V C R (.e e) (.e e'))
    : (∃ v v', e = .v v ∧ e' = .v v' ∧ V v v') ∨ e.isValue = false := by
  cases h <;> simp
  assumption

theorem mapM_asValue_rel {V C R} {es es' : List RExp} (h : Alpha V C R (.es es) (.es es'))
    : es.mapM RExp.asValue = none
      ∨ ∃ vs vs',
          es.mapM RExp.asValue = some vs
          ∧ es'.mapM RExp.asValue = some vs'
          ∧ List.Forall₂ V vs vs' := by
  induction es generalizing es' with
  | nil => cases h; exact .inr ⟨[], [], rfl, rfl, .nil⟩
  | cons e es ih =>
      cases h with
      | cons h1 h2 =>
          rcases h1.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h1
          · rcases ih h2 with h | ⟨vs, vs', h, h', hvs⟩
            · left; simp [List.mapM_cons, h]
            · right; exact ⟨v :: vs, v' :: vs', by simp [List.mapM_cons, h],
                by simp [List.mapM_cons, h'], .cons hv hvs⟩
          · left
            cases e <;> simp at h1 <;> rfl

theorem SetRel.of_empty {T T' : Set ContTr} (h : T = ∅)
    : SetRel A B C σ σ' used used' T T' :=
  h ▸ .empty

theorem nil_of_not_value {e : RExp} (h : e.isValue = false) (v : Val) : e ≠ .v v := by
  rintro rfl; simp at h

/-- Rules (43) and (44) in one equation. -/
theorem evalBase_lframe {l : Label} {body e : RExp} (h : e.isValue = false)
    : evalBase σ (.lframe l body e) used
      = match (nextExp e RExp.isValue).1 with
        | .brk l' (.v v) =>
            if l == l' then
              {(SymTrace.singleton σ, ⟨.v v⟩)}
            else
              {(SymTrace.singleton σ, ⟨.brk l' (.v v)⟩)}
        | .cont l' =>
            if l == l' then
              {(SymTrace.singleton σ, ⟨.loop l body⟩)}
            else
              {(SymTrace.singleton σ, ⟨.cont l'⟩)}
        | _ => ∅ := by
  cases e <;> first | rfl | simp at h

/-- The rule for jumps out of a block and panics. -/
theorem evalBase_block {s : List RStmt} {e : RExp} {xs : List RVar}
    (h : (RExp.blockHead s e).isValue = false)
    : evalBase σ (.block s e xs) used
      = if (nextExp (RExp.blockHead s e) RExp.isValue).1.leavesBlock then
          {(
            [.state σ, .state (σ.removeAll xs)],
            ⟨(nextExp (RExp.blockHead s e) RExp.isValue).1⟩
          )}
        else
          ∅ := by
  rcases s with _ | ⟨a | ⟨_, a⟩, s⟩
  · cases e <;> first | rfl | simp at h
  all_goals
    cases a <;> first | rfl | simp at h

theorem evalBase_block_rel (hA : Inj A) (hσ : StRel A B σ σ') {s s' : List RStmt}
    {e e' : RExp} {xs xs' : List RVar} (hx : List.Forall₂ A xs xs')
    (h : ERel A B C (RExp.blockHead s e) (RExp.blockHead s' e'))
    (hv : (RExp.blockHead s e).isValue = false)
    : SetRel A B C σ σ' used used' (evalBase σ (.block s e xs) used)
        (evalBase σ' (.block s' e' xs') used') := by
  have hn := (nextExp_rel h RExp.isValue fun _ _ h => h.isValue_eq).1
  rw [evalBase_block hv, evalBase_block (h.isValue_eq ▸ hv), hn.leavesBlock_eq]
  split
  · exact .single
      (.update hA (fun _ _ h => h) (hσ.removeAll hA hx) (fun _ _ h => .inl h)
        (SymState.removeAll_isConcrete xs) (SymState.removeAll_isConcrete xs') hn)
      (by simp)
  · exact .empty

theorem forall₂_get {V : Val → Val → Prop} {vs vs' : List Val} (h : List.Forall₂ V vs vs')
    {i : Nat} (hi : i < vs.length) (hi' : i < vs'.length)
    : V vs[i] vs'[i] :=
  List.Forall₂.get h hi hi'

/-- All rules of `evalBase`. -/
theorem evalBase_rel (hA : Inj A) (hB : Inj B) (hσ : StRel A B σ σ')
    (hU : ∀ u v, A u v → used.var u ∧ used'.var v)
    (hL : ∃ L : List LVar, ∀ x, used'.var x → x ∈ L) {e e' : RExp} (h : ERel A B C e e')
    (hf : ∃ b, σ'.containsBId b = false ∧ used'.bid b = false)
    : SetRel A B C σ σ' used used' (evalBase σ e used) (evalBase σ' e' used') := by
  have hl₀ : ∀ {X}, used.var X = false → ∀ v, ¬ A X v := fun h v hv => by
    rw [(hU _ v hv).1] at h; cases h
  have hr₀ : ∀ {Y}, used'.var Y = false → ∀ u, ¬ A u Y := fun h u hu => by
    rw [(hU u _ hu).2] at h; cases h
  have hu : ERel A B C RExp.unit RExp.unit := .v (.refl_source _ (by simp))
  cases h with
  | v | cont | tuple | arr | brk => exact .of_empty rfl
  | panic => exact .single (.panic hu) (by simp)
  | loop h1 => exact .silent (.lframe h1 h1)
  | x h1 =>
      refine .silent (.v ?_)
      have hd : ValRel A B (SVal.asVal! .sym) (SVal.asVal! .sym) := by
        refine .refl_source _ ?_
        rw [show SVal.asVal! .sym = default from Option.get!_none]
        simp [default, instInhabitedVal.default]
      rcases hσ.find _ _ h1 with ⟨h2, h3⟩ | ⟨s, s', h2, h3, h4⟩
      · simp only [SymState.find?] at h2 h3
        simp only [SymState.find!, h2, h3]
        exact hd
      simp only [SymState.find?] at h2 h3
      simp only [SymState.find!, h2, h3, Option.get!_some]
      cases s <;> cases s' <;> simp only [SValRel] at h4
      · exact hd
      · exact h4
  | @get i i' _ h1 =>
      rintro _ ⟨X, hX, rfl⟩
      constructor
      · intro i₀
        obtain ⟨L, hL⟩ := hL
        obtain ⟨Ys, hl, _, hY⟩ := exists_fresh (σ'.dom ++ L) 1
        match Ys, hl with
        | [Y], _ =>
            have := hY Y (by simp)
            simp only [List.mem_append, not_or] at this
            exact ⟨
              _,
              ⟨Y, ⟨this.1, Bool.eq_false_iff.mpr (this.2 ∘ hL Y)⟩, rfl⟩,
              by simp [InvId]
            ⟩
      · rintro _ ⟨Y, hY, rfl⟩
        exact .comp h1 hX hY
          (.block (.cons (.inl ⟨rfl, rfl⟩) .nil) (.x (.inl ⟨rfl, rfl⟩)))
  | @not _ a a' h1 =>
      rcases h1.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h1
      · cases v <;> cases v' <;> simp only [ValRel] at hv
        case b.b b b' =>
          subst hv
          cases b <;> exact .silent (.v (by simp))
        all_goals exact .of_empty rfl
      · refine .of_empty ?_
        cases a <;> first | rfl | simp at h1
  | @ret _ a a' h1 =>
      rcases h1.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h1
      · exact .single (.ret hv hu) (by simp)
      · refine .of_empty ?_
        cases a <;> first | rfl | simp at h1
  | @enumerate _ a a' n h1 =>
      rcases h1.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h1
      · refine .silent (.v ?_)
        rw [ValRel, valsRel_iff]
        induction n with
        | zero => exact .nil
        | succ n ih => exact .cons hv ih
      · refine .of_empty ?_
        cases a <;> first | rfl | simp at h1
  | @tplField _ a a' n h1 =>
      rcases h1.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h1
      · cases v <;> cases v' <;> simp only [ValRel] at hv
        case tuple.tuple vs vs' =>
          rw [valsRel_iff] at hv
          have hl := hv.length_eq
          simp only [evalBase]
          split
          · rename_i hn
            rw [dite_eq_left (hl ▸ hn)]
            exact .silent (.v (forall₂_get hv _ _))
          · exact .of_empty rfl
        all_goals exact .of_empty rfl
      · refine .of_empty ?_
        cases a <;> first | rfl | simp at h1
  | refS h1 | refM h1 =>
      cases h1
      case x x y h1 =>
        rintro _ ⟨b, hb, rfl⟩
        obtain ⟨b', hb'⟩ := hf
        exact ⟨
          fun _ => ⟨_, ⟨b', hb', rfl⟩, by simp [InvId]⟩,
          by
            rintro _ ⟨c, hc, rfl⟩
            exact .borrow hb hc (.v ⟨h1, .inl ⟨rfl, rfl⟩⟩)
        ⟩
      all_goals exact .of_empty rfl
  | @block _ xs xs' a a' xs_xs' h1 =>
      rcases h1.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h1
      · exact .single
          (.update hA (fun _ _ h => h) (hσ.removeAll hA xs_xs') (fun _ _ h => .inl h)
            (SymState.removeAll_isConcrete xs) (SymState.removeAll_isConcrete xs') (.v hv))
          (by simp)
      · exact evalBase_block_rel hA hσ xs_xs' (s := []) (s' := []) ‹_› h1
  | @expr _ _ _ a a' s e s' e' hx h1 h2 =>
      rcases h1.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h1
      · exact .silent (h2.withScope hx)
      · exact evalBase_block_rel hA hσ hx (s := .expr _ :: _) (s' := .expr _ :: _) ‹_› h1
  | @decl _ _ _ e1 e1' x y s e s' e' hx h1 h2 =>
      rcases h1.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h1
      · rintro _ ⟨X, hX, rfl⟩
        constructor
        · intro i₀
          obtain ⟨L, hL⟩ := hL
          obtain ⟨Ys, hl, _, hY⟩ := exists_fresh (σ'.dom ++ (RExp.block s' e').declVars ++ L) 1
          match Ys, hl with
          | [Y], _ =>
              have := hY Y (by simp)
              simp only [List.mem_append, not_or] at this
              exact ⟨
                _,
                ⟨Y, ⟨this.1.1, this.1.2, Bool.eq_false_iff.mpr (this.2 ∘ hL Y)⟩, rfl⟩,
                by simp [InvId]
              ⟩
        · rintro _ ⟨Y, hY, rfl⟩
          have hX' : ∀ v, ¬ A X v := hl₀ hX.2.2
          have hY' : ∀ u, ¬ A u Y := hr₀ hY.2.2
          refine .update (hA.upd X Y) (upd_of_fresh hX' hY') (hσ.insert_fresh hX' hY' hv) upd_dom
            (SymState.insert_isConcrete X v) (SymState.insert_isConcrete Y v') ?_
          have h3 := (h2.rename_both hX' hY' hX.2.1 hY.2.1).mono (fun _ _ h => h) (fun _ _ h => h)
            fun _ _ h _ _ => h.mono (B' := B) (upd_of_fresh hX' hY') fun _ _ h _ _ => h
          simp only [RExp.rename, List.map_nil] at h3
          exact h3.withScope
            (List.rel_append (hx.imp (upd_of_fresh hX' hY')) (.cons (.inl ⟨rfl, rfl⟩) .nil))
      · exact evalBase_block_rel hA hσ hx (s := .decl _ _ :: _) (s' := .decl _ _ :: _) ‹_› h1
  | @ife _ a a' _ _ _ _ h1 h2 h3 =>
      rcases h1.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h1
      · cases v <;> cases v' <;> simp only [ValRel] at hv
        case b.b b b' =>
          subst hv
          cases b
          · exact .silent h3
          · exact .silent h2
        all_goals exact .of_empty rfl
      · refine .of_empty ?_
        cases a <;> first | rfl | simp at h1
  | @assign _ a a' b b' h1 h2 =>
      rcases h2.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h2
      · cases h1
        case x x y h1 =>
          exact .single
            (.update hA (fun _ _ h => h) (hσ.insert hA h1 hv) (fun _ _ h => .inl h)
              (SymState.insert_isConcrete x v) (SymState.insert_isConcrete y v') hu)
            (by simp)
        all_goals exact .of_empty rfl
      · refine .of_empty ?_
        cases a <;> first | rfl | (cases b <;> first | rfl | simp at h2)
  | @mtch _ e1 e1' as as' h1 h2 =>
      rcases h1.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h1
      · cases h2 with
        | noArms => exact .of_empty rfl
        | @arm _ a a' as as' pat hs ha h2 h3 =>
            have := patMatch_isSome hA hB hv pat hs σ σ'
            simp only [evalBase]
            cases hm : patMatch pat σ v
            <;> cases hm' : patMatch pat σ' v'
            <;> simp only [hm, hm', Option.isSome_none, Option.isSome_some, reduceCtorEq]
                  at this ⊢
            · exact .silent (.mtch (.v hv) h3)
            · exact matchArm_rel hA hB hσ hU hL hs ha hv h2
      · refine .of_empty ?_
        cases e1 <;> first | rfl | simp at h1
  | @call _ es es' foo h1 =>
      rcases mapM_asValue_rel h1 with h | ⟨vs, vs', h, h', hvs⟩
      · refine .of_empty ?_
        simp only [evalBase, h]; rfl
      · simp only [evalBase, h, h']
        rintro _ ⟨i, rfl⟩
        refine ⟨fun i₀ => ⟨_, ⟨i₀, rfl⟩, by simp [InvId]⟩, ?_⟩
        rintro _ ⟨i', rfl⟩
        exact .inv hvs fun C' _ h => .get h
  | @lframe _ b b' a a' l h1 h2 =>
      rcases h2.value_cases with ⟨v, v', rfl, rfl, hv⟩ | hv
      · exact .silent (.loop h1)
      · have hn := (nextExp_rel h2 RExp.isValue fun _ _ h => h.isValue_eq).1
        rw [evalBase_lframe hv, evalBase_lframe (h2.isValue_eq ▸ hv)]
        generalize (nextExp a RExp.isValue).1 = n, (nextExp a' RExp.isValue).1 = n' at hn
        cases hn
        case cont l' =>
          dsimp only
          split
          · exact .silent (.loop h1)
          · exact .silent .cont
        case brk e e' l' h =>
          rcases h.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h
          · dsimp only
            split
            · exact .silent (.v hv)
            · exact .silent (.brk (.v hv))
          · refine .of_empty ?_
            cases e <;> first | rfl | simp at h
        all_goals exact .of_empty rfl
  | @index _ a a' b b' h1 h2 =>
      rcases h1.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h1
      · rcases h2.value_cases with ⟨w, w', rfl, rfl, hw⟩ | h2
        · cases v <;> cases v' <;> simp only [ValRel] at hv
          case arr.arr vs vs' =>
            cases w <;> cases w' <;> simp only [ValRel] at hw
            case z.z i i' =>
              subst hw
              rw [valsRel_iff] at hv
              have hl := hv.length_eq
              simp only [evalBase]
              split
              · rename_i hn
                rw [dite_eq_left (hl ▸ hn)]
                exact .silent (.v (forall₂_get hv _ _))
              · rename_i hn
                rw [dite_eq_right (hl ▸ hn)]
                exact .silent .panic
            all_goals exact .of_empty rfl
          all_goals exact .of_empty rfl
        · refine .of_empty ?_
          cases v <;> first | rfl | (cases b <;> first | rfl | simp at h2)
      · refine .of_empty ?_
        cases a <;> first | rfl | simp at h1
  | @op _ a a' b b' o h1 h2 =>
      rcases h1.value_cases with ⟨v, v', rfl, rfl, hv⟩ | h1
      · cases v <;> cases v' <;> simp only [ValRel] at hv
        case z.z n n' =>
          subst hv
          rcases h2.value_cases with ⟨w, w', rfl, rfl, hw⟩ | h2
          · cases w <;> cases w' <;> simp only [ValRel] at hw
            case z.z m m' =>
              subst hw
              cases o <;> simp only [evalBase]
              case le => exact .silent (.v (by simp))
              all_goals
                split
                · exact .silent (.v (by simp))
                · exact .silent .panic
            all_goals (cases o <;> exact .of_empty rfl)
          · refine .of_empty ?_
            cases o <;> (cases b <;> first | rfl | simp at h2)
        all_goals (cases o <;> exact .of_empty rfl)
      · refine .of_empty ?_
        cases a <;> first | simp at h1; done | (cases o <;> rfl)

/-- Related expressions and states have related results. -/
theorem eval_rel (hA : Inj A) (hB : Inj B) (hσ : StRel A B σ σ')
    (hU : ∀ u v, A u v → used.var u ∧ used'.var v)
    (hL : ∃ L : List LVar, ∀ x, used'.var x → x ∈ L) {e e' : RExp} (h : ERel A B C e e')
    (hf : ∃ b, σ'.containsBId b = false ∧ used'.bid b = false)
    (hu : ∀ b, e.containsBId b → used.bid b) (hu' : ∀ b, e'.containsBId b → used'.bid b)
    : SetRel A B C σ σ' used used' (eval σ e used) (eval σ' e' used') := by
  rintro ⟨τ, ⟨m⟩⟩ hm
  obtain ⟨m₀, hc, rfl⟩ := (mem_eval_iff σ e τ m).mp hm
  have hr := evalBase_rel (used := used) (used' := used') hA hB hσ hU hL (decompose_rel h).1 hf _ hc
  constructor
  · intro i₀
    obtain ⟨⟨τ', ⟨m'⟩⟩, h1, h2⟩ := hr.1 i₀
    exact ⟨_, (mem_eval_iff σ' e' τ' _).mpr ⟨m', h1, rfl⟩, h2⟩
  · rintro ⟨τ', ⟨m'⟩⟩ hm'
    obtain ⟨m₀', hc', rfl⟩ := (mem_eval_iff σ' e' τ' m').mp hm'
    have hr := hr.2 _ hc'
    -- the context is related for the extended relations as well
    have ctx : ∀ {A' : LVar → LVar → Prop} {B' : BId → BId → Prop} {C' : CId → CId → Prop},
        (∀ u v, A u v → A' u v)
        → (∀ b c, B b c → used.bid b → used'.bid c → B' b c)
        → (∀ i j, C i j → C' i j) → ERel A' B' C' m₀ m₀'
        → ERel A' B' C' ((decompose e).2 m₀) ((decompose e').2 m₀') := by
      intro A' B' C' hA' hB' hC' hm
      have h' : ERel A' B' C' e e' := Alpha.mono h hA' hC' fun v w hv h1 h2 =>
        hv.mono hA' fun b c hbc hb hc => hB' b c hbc (hu b (h1 b hb)) (hu' c (h2 c hc))
      exact (decompose_rel h').2 _ _ hm
    have rfl' : ∀ b c, B b c → used.bid b → used'.bid c → B b c := fun _ _ h _ _ => h
    cases hr with
    | silent hm => exact .silent (ctx (fun _ _ h => h) rfl' (fun _ _ h => h) hm)
    | borrow hb hb' hm =>
        refine .borrow hb hb'
          (ctx (fun _ _ h => h) (fun b c h h1 h2 => ?_) (fun _ _ h => h) hm)
        exact .inr
          ⟨by rintro rfl; simp [hb.2] at h1, by rintro rfl; simp [hb'.2] at h2, h⟩
    | update hA' hAA hσ' hd h1 h2 hm =>
        exact .update hA' hAA hσ' hd h1 h2 (ctx hAA rfl' (fun _ _ h => h) hm)
    | panic hm => exact .panic (ctx (fun _ _ h => h) rfl' (fun _ _ h => h) hm)
    | ret hv hm => exact .ret hv (ctx (fun _ _ h => h) rfl' (fun _ _ h => h) hm)
    | inv hv hm =>
        exact .inv hv fun C' hC hi => ctx (fun _ _ h => h) rfl' hC (hm C' hC hi)
    | comp hC hX hX' hm =>
        exact .comp hC hX hX' (ctx (upd_of_fresh (fun v hv => by have := (hU _ _ hv).1; simp [hX.2] at this)
          (fun u hu => by have := (hU _ _ hu).2; simp [hX'.2] at this)) rfl' (fun _ _ h => h) hm)

end
