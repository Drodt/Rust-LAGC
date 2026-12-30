import RustLAGC.Eval.ScopesRules

/-!
  `RExp.normalize` keeps the properties of an expression that the proof of Lemma 3.23 needs. The rules of
  the global semantics normalize an expression before they evaluate it, see `Step`.
-/

/-! ### Equality up to names -/

/-- `RExp.normalize` for all parts of an expression. The arms of a `match` are not normalized. -/
def Syn.normalize : Syn → Syn
  | .e a => .e a.normalize
  | .es l => .es (l.map RExp.normalize)
  | .arms l => .arms l

/-- Lists are related for both `.tuple` and `.arr`. -/
def ListClosed (V : Val → Val → Prop) : Prop :=
  ∀ vs ws, List.Forall₂ V vs ws → V (.tuple vs) (.tuple ws) ∧ V (.arr vs) (.arr ws)

theorem ValRel.listClosed (A : LVar → LVar → Prop) (B : BId → BId → Prop)
    : ListClosed (ValRel A B) :=
  fun _ _ h => by
    simpa [valsRel_iff] using h

/-- Normalized expressions are equal up to names if the original ones are. -/
theorem Alpha.normalize {V : Val → Val → Prop} {C : CId → CId → Prop} (hV : ListClosed V)
    {R s t} (h : Alpha V C R s t)
    : Alpha V C R s.normalize t.normalize := by
  induction h with
  | arr h ih | tuple h ih =>
      simp only [Syn.normalize, RExp.normalize, List.attach_map_val (f := RExp.normalize)]
        at ih ⊢
      rcases mapM_asValue_rel ih with h1 | ⟨vs, vs', h1, h2, h3⟩
      · have h2 := (mapM_asValue_rel ih.symm).resolve_right (by
          rintro ⟨_, _, _, h2, _⟩; rw [h1] at h2; cases h2)
        rw [h1, h2]
        constructor; exact ih
      · rw [h1, h2]
        first | exact .v (hV _ _ h3).1 | exact .v (hV _ _ h3).2
  | call h ih =>
      simp only [Syn.normalize, RExp.normalize, List.attach_map_val (f := RExp.normalize)]
        at ih ⊢
      exact .call ih
  | mtch h1 h2 ih _ =>
      simp only [Syn.normalize, RExp.normalize] at ih ⊢
      exact .mtch ih h2
  | noArms => exact .noArms
  | arm hs ha h1 h2 => exact .arm hs ha h1 h2
  | block hx h ih =>
      simp only [Syn.normalize, RExp.normalize] at ih ⊢
      exact .block hx ih
  | expr hx h1 h2 ih1 ih2 =>
      simp only [Syn.normalize, RExp.normalize, List.map_cons, RStmt.normalize]
        at ih1 ih2 ⊢
      exact .expr hx ih1 ih2
  | decl hx h1 h2 ih1 ih2 =>
      simp only [Syn.normalize, RExp.normalize, List.map_cons, RStmt.normalize]
        at ih1 ih2 ⊢
      exact .decl hx ih1 ih2
  | v h | x h | get h =>
      simp only [Syn.normalize, RExp.normalize]; constructor; exact h
  | _ =>
      simp only [Syn.normalize, RExp.normalize, List.map_nil, List.map_cons] at *
      constructor <;> assumption

/-! ### Names -/

theorem mapM_asValue_eq {es : List RExp} {vs : List Val}
    (h : es.mapM RExp.asValue = some vs)
    : es = vs.map .v := by
  induction es generalizing vs with
  | nil => cases h; rfl
  | cons e es ih =>
      rw [List.mapM_cons] at h
      cases e <;> simp only [RExp.asValue, Option.bind_eq_bind, Option.bind_some,
        Option.bind_none, reduceCtorEq] at h
      cases h' : es.mapM RExp.asValue with
      | none => rw [h'] at h; cases h
      | some ws => rw [h'] at h; cases h; rw [ih h']; rfl

private theorem containsBId_tuple (es : List RExp) (b : BId)
    : (RExp.tuple es).containsBId b = es.any (·.containsBId b) := by
  simp [RExp.containsBId]

private theorem containsBId_arr (es : List RExp) (b : BId)
    : (RExp.arr es).containsBId b = es.any (·.containsBId b) := by simp [RExp.containsBId]

private theorem containsBId_call (f : String) (es : List RExp) (b : BId)
    : (RExp.call f es).containsBId b = es.any (·.containsBId b) := by
  simp [RExp.containsBId]

theorem RExp.normalize_containsBId (e : RExp) (b : BId)
    : e.normalize.containsBId b = e.containsBId b := by
  have key
      : ∀ es : List RExp,
          (∀ e ∈ es, e.normalize.containsBId b = e.containsBId b)
          → (es.map RExp.normalize).any (·.containsBId b) = es.any (·.containsBId b) := by
    intro es h
    induction es with
    | nil => rfl
    | cons e es ih => simp at h; simp [h.1, ih h.2]
  have attach : ∀ es : List RExp,
      es.attach.any (fun e => e.1.containsBId b) = es.any (·.containsBId b) := by simp
  fun_induction RExp.containsBId e b with
  | case19 es ih | case20 es ih =>
      have ih := key es ih
      simp only [RExp.normalize, List.attach_map_val (f := RExp.normalize)]
      split
      · rename_i hm
        rw [mapM_asValue_eq hm] at ih
        rw [attach, ← ih]
        simp [RExp.containsBId, Function.comp_def]
      · simpa only [containsBId_tuple, containsBId_arr, attach] using ih
  | case21 f es ih =>
      have ih := key es ih
      simp only [RExp.normalize, List.attach_map_val (f := RExp.normalize)]
      simpa only [containsBId_call, attach] using ih
  | _ => simp_all [RExp.normalize, RStmt.normalize, RExp.containsBId]

/-! ### Source expressions -/

theorem RExp.normalize_isSource (e : RExp) (h : e.isSource) : e.normalize.isSource := by
  have key : ∀ es : List RExp, (∀ e ∈ es, e.isSource → e.normalize.isSource) →
      es.all (·.isSource) → (es.map RExp.normalize).all (·.isSource) := by
    intro es h h'
    simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at h' ⊢
    exact fun e he => h e he (h' e he)
  fun_induction RExp.isSource e with
  | case19 es ih | case20 es ih =>
      have ih := key es ih (by simpa using h)
      simp only [RExp.normalize, List.attach_map_val (f := RExp.normalize)]
      split
      · rename_i hm
        rw [mapM_asValue_eq hm] at ih
        simpa [RExp.isSource] using ih
      · simpa [RExp.isSource] using ih
  | case21 f es ih =>
      have ih := key es ih (by simpa using h)
      simp only [RExp.normalize, List.attach_map_val (f := RExp.normalize)]
      simpa [RExp.isSource] using ih
  | _ => simp_all [RExp.normalize, RStmt.normalize, RExp.isSource]

/-! ### Open blocks -/

theorem Plain.normalize {D : List LVar} {e : RExp} (h : Plain D e)
    : Plain D e.normalize := by
  obtain ⟨e₀, hs, h⟩ := h
  exact ⟨e₀.normalize, e₀.normalize_isSource hs, h.normalize fun _ _ _ => ⟨trivial, trivial⟩⟩

theorem RExp.normalize_of_isValue {e : RExp} (h : e.isValue) : e.normalize = e := by
  cases e <;> simp at h
  simp

/-- Normalizing an expression does not change its open blocks. -/
theorem Live.normalize {p D s Y} (h : Live p D s Y) : Live p D s.normalize Y := by
  induction h with
  | arr h ih | tuple h ih =>
      simp only [Syn.normalize, RExp.normalize, List.attach_map_val (f := RExp.normalize)]
        at ih ⊢
      split
      · rename_i hm
        rw [mapM_asValue_eq hm] at ih
        rw [(ih.of_all .value (by simp)).1]
        exact .v
      · constructor; exact ih
  | call h ih =>
      simp only [Syn.normalize, RExp.normalize, List.attach_map_val (f := RExp.normalize)]
        at ih ⊢
      exact .call ih
  | op h1 h2 h ih1 ih2 =>
      simp only [Syn.normalize, RExp.normalize] at ih1 ih2 ⊢
      exact .op ih1 ih2 (h.imp_right fun h => by rwa [RExp.normalize_of_isValue h])
  | assign h1 h2 h ih1 ih2 =>
      simp only [Syn.normalize, RExp.normalize] at ih1 ih2 ⊢
      exact .assign ih1 ih2 (h.imp_right fun h => by rwa [RExp.normalize_of_isValue h])
  | index h1 h2 h ih1 ih2 =>
      simp only [Syn.normalize, RExp.normalize] at ih1 ih2 ⊢
      exact .index ih1 ih2 (h.imp_right fun h => by rw [h.2]; exact h)
  | cons h1 h2 h ih1 ih2 =>
      simp only [Syn.normalize, List.map_cons] at ih1 ih2 ⊢
      exact .cons ih1 ih2 (h.imp_right fun h => by rw [h.2]; exact h)
  | loop h => simp only [Syn.normalize, RExp.normalize]; exact .loop h.normalize
  | lframe h1 h2 ih =>
      simp only [Syn.normalize, RExp.normalize] at ih ⊢
      exact .lframe h1.normalize ih
  | ife h1 h2 h3 ih =>
      simp only [Syn.normalize, RExp.normalize] at ih ⊢
      exact .ife ih h2.normalize h3.normalize
  | mtch h1 h2 ih =>
      simp only [Syn.normalize, RExp.normalize] at ih ⊢
      exact .mtch ih h2
  | block h ih =>
      simp only [Syn.normalize, RExp.normalize] at ih ⊢
      exact .block ih
  | expr h h2 ih =>
      have h2 := h2.normalize
      simp only [Syn.normalize, RExp.normalize, List.map_cons, RStmt.normalize] at ih h2 ⊢
      exact .expr ih h2
  | decl h h2 ih =>
      have h2 := h2.normalize
      simp only [Syn.normalize, RExp.normalize, List.map_cons, RStmt.normalize] at ih h2 ⊢
      exact .decl ih h2
  | x h => simp only [Syn.normalize, RExp.normalize]; exact .x h
  | _ =>
      simp only [Syn.normalize, RExp.normalize, List.map_nil] at *
      first | (constructor; done) | (constructor; assumption)

/-! ### Waiting for the result of a call -/

theorem mapM_asValue_none {pre post : List RExp} {a : RExp} (h : a.isValue = false)
    : (pre ++ [a] ++ post).mapM RExp.asValue = none := by
  cases hm : (pre ++ [a] ++ post).mapM RExp.asValue with
  | none => rfl
  | some vs =>
      have h1 := mapM_asValue_eq hm
      have h2 : a ∈ vs.map RExp.v := by rw [← h1]; simp
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp h2
      simp at h

/-- If `?i` replaces the redex in a normalized expression, then the result is normalized. -/
theorem nextExp_get_normalized (e : RExp) (p : RExp → Bool) (i : CId)
    (h : e.normalize = e)
    : ((nextExp e p).2 (.get i)).normalize = (nextExp e p).2 (.get i)
      ∧ ((nextExp e p).2 (.get i)).isValue = false := by
  fun_induction nextExp e p with
  | case33 _ _ hall _ _ hs' | case36 _ _ hall _ _ hs' | case44 _ _ _ hall _ _ hs' =>
    obtain ⟨_, _, _, h'⟩ := splitExprList_some hall
    simp [h'] at hs'
  | case32 | case35 | case43 =>
    rename_i ih
    simp only [‹nextExp _ _ = (_, _)›] at ih
    have h := by first | exact normalized_tuple h | exact normalized_arr h | exact normalized_call h
    have ih := ih (map_normalize_eq_self h _ ‹_ ∈ _›)
    have h0 := splitExprList_eq ‹splitExprList _ _ = (_, some _, _)›
    rw [h0] at h
    simp only [List.map_append, List.map_cons] at h
    have h' := List.append_inj h (by simp)
    simp only [List.cons.injEq] at h'
    simp only [RExp.normalize, List.attach_map_val (f := RExp.normalize), List.map_append,
      List.map_cons, List.map_nil, h'.1, h'.2.2, ih.1, mapM_asValue_none ih.2]
    simp
  | _ =>
    first
    | (simp [RExp.normalize]; done)
    | (rename_i ih
       simp only [‹nextExp _ _ = (_, _)›] at ih
       simp [RExp.normalize, RStmt.normalize] at h
       have ih := ih (by simp [h])
       simp [RExp.normalize, RStmt.normalize, h, ih.1])

theorem RExp.normalize_isNormalized' (e : RExp)
    : e.normalize.normalize = e.normalize := by
  simpa using e.normalize_isNormalized

/-- An expression still waits for the result `?i` if it is normalized after `?i` replaced the redex. -/
theorem decompose_normalize_get {e : RExp} (h : ¬ Inert (decompose e.normalize).1)
    (i : CId)
    : (decompose ((decompose e.normalize).2 (.get i)).normalize).1 = .get i := by
  have hd := (decompose_cases e.normalize).resolve_right fun ⟨_, _, _, _, _, _, hi, _⟩ => h hi
  have h1 := (nextExp_get_normalized _ RExp.isValue i e.normalize_isNormalized').1
  rw [← hd] at h1
  rw [h1]
  exact decompose_get h i
