import RustLAGC.Eval.Basic

/-- The hole returned by `nextExp` plugs the selected subexpression back into the original. -/
theorem next_wf (e e' : RExp) (stop : RExp → Bool) (he : HoleExp) (res : nextExp e stop = (e', he)) :
  he e' = e := by
  fun_induction nextExp e stop generalizing e' he with
  -- `tuple`/`arr`: the unreachable `panic!` branch contradicts `splitExprList_some`
  | case27 _ _ hall _ _ hs | case30 _ _ hall _ _ hs =>
    obtain ⟨_, _, _, hs'⟩ := splitExprList_some hall
    simp [hs'] at hs
  -- `tuple`/`arr`: recursing into the split-off element
  | case26 _ _ _ _ _ _ hs _ _ _ hn ih | case29 _ _ _ _ _ _ hs _ _ _ hn ih =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
    simp [ih _ _ hn, ← splitExprList_eq hs]
  -- all other cases: either the identity hole, or a single recursive call
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
    first | rfl | (rename_i hn ih; simp [ih _ _ hn])

/-- If `nextExp` returns the identity hole, the selected expression is `e` itself. -/
theorem next_id (e e' : RExp) (stop : RExp → Bool) (res : nextExp e stop = (e', id)) : e' = e :=
  next_wf e e' stop id res

/-- The expression selected by `nextExp` is no larger than the input. -/
theorem nextExp_fst_size {e e' : RExp} {stop : RExp → Bool} {he : HoleExp}
    (h : nextExp e stop = (e', he)) : sizeOf e' ≤ sizeOf e := by
  have := (nextExp_sizeOf e stop).1
  rwa [h] at this

/-- If `nextExp` stops at `e` itself, its hole is the identity. -/
theorem nextExp_self_hole (e : RExp) (stop : RExp → Bool) (h : (nextExp e stop).1 = e) :
    (nextExp e stop).2 = id := by
  fun_induction nextExp e stop <;> simp_all
  all_goals exfalso
  all_goals first
    | (have h1 := nextExp_fst_size ‹nextExp _ _ = _›; simp at h1; omega)
    | (have h1 := nextExp_fst_size ‹nextExp _ _ = _›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ _›
       simp at h1; omega)
    | (obtain ⟨_, _, _, h'⟩ := splitExprList_some (by simpa using ‹∃ x, x ∈ _ ∧ _›); simp_all)

/-- `replaceCont` with the identity changes nothing. -/
@[simp] theorem replaceCont_id (T : Set ContTr) : replaceCont T id = T := by
  simp [replaceCont]

/-- Two `replaceCont`s compose. -/
theorem replaceCont_comp (T : Set ContTr) (f g : RExp → RExp) :
    replaceCont (replaceCont T g) f = replaceCont T (f ∘ g) := by
  simp [replaceCont, Set.image_image]

/-- One unfolding of `evalN`: evaluate the selected subexpression and plug the result into the hole. -/
theorem evalN_hole (σ : SymState) (e e' : RExp) (he : HoleExp) (h : nextExp e RExp.isValue = (e', he)) :
    evalN σ e = replaceCont (evalN σ e') he := by
  by_cases hid : e' = e
  · subst hid
    have := nextExp_self_hole e' RExp.isValue (by simp [h])
    simp [h] at this
    simp [this]
  · rw [evalN]
    split
    rename_i e'' he'' h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h'.symm.trans h)
    simp [hid]

/-- `eval` on `.not e` for a non-value `e` evaluates `e` and wraps the result in `.not`. -/
theorem eval_not_of_not_isValue (σ : SymState) (e : RExp) (h : ¬ e.isValue) :
    eval σ (.not e) = replaceCont (eval σ e) .not := by
  cases e <;> simp at h <;> rw [eval.eq_def]

/-- `eval` on `.op e1 o e2` with a non-value `e1` evaluates `e1` first. -/
theorem eval_op_of_not_isValue_left (σ : SymState) (e1 e2 : RExp) (o : ROp) (h : ¬ e1.isValue) :
    eval σ (.op e1 o e2) = replaceCont (eval σ e1) (.op · o e2) := by
  cases e1 <;> simp at h <;> cases o <;> rw [eval.eq_def]

/-- `eval` on `.op (.v v1) o e2` with a non-value `e2` evaluates `e2`. -/
theorem eval_op_of_not_isValue_right (σ : SymState) (v1 : Val) (e2 : RExp) (o : ROp)
    (h : ¬ e2.isValue) :
    eval σ (.op (.v v1) o e2) = replaceCont (eval σ e2) (.op (.v v1) o ·) := by
  cases e2 <;> simp at h <;> cases o <;> cases v1 <;> rw [eval.eq_def]

theorem eval_equiv (σ : SymState) (e : RExp) (hN : e.isNormalized) : eval σ e = evalN σ e := by
  induction e with
  | v | pv | panic | loop =>
    unfold eval evalN nextExp
    simp [*]
  | not e1 ih =>
    by_cases hv : e1.isValue
    · -- `e1` is a value: both functions take the same base case
      obtain ⟨vl, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
      unfold eval evalN nextExp
      cases vl with
      | b bv => cases bv <;> simp [RExp.isValue, RExp.asValue]
      | _ => simp [RExp.isValue, RExp.asValue]
    · -- `e1` is not a value: both functions evaluate `e1` and wrap the result in `.not`
      have hN1 : e1.isNormalized := by simpa [RExp.normalize] using hN
      rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
      have h1 : nextExp (.not e1) RExp.isValue = (e', .not ∘ he) := by
        rw [nextExp]; simp_all
      rw [eval_not_of_not_isValue σ e1 hv, ih hN1, evalN_hole σ _ _ _ h1,
        evalN_hole σ e1 _ _ hn, replaceCont_comp]
  | op o e1 e2 e1ih e2ih =>
    simp only [RExp.isNormalized, RExp.normalize, RExp.op.injEq, true_and, decide_eq_true_eq] at hN
    by_cases hv1 : e1.isValue
    · obtain ⟨vl1, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
      by_cases hv2 : e2.isValue
      · -- both operands are values: both functions take the same base case
        obtain ⟨vl2, rfl⟩ : ∃ vl, e2 = .v vl := by cases e2 <;> simp_all
        unfold eval evalN nextExp
        cases o <;> cases vl1 <;> cases vl2 <;> simp
      · -- only `e2` is left to evaluate
        rcases hn : nextExp e2 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.op (.v vl1) o e2) RExp.isValue = (e', (.op (.v vl1) o ·) ∘ he) := by
          rw [nextExp]; simp_all
        rw [eval_op_of_not_isValue_right σ vl1 e2 o hv2, e2ih (by simpa using hN.2),
          evalN_hole σ _ _ _ h1, evalN_hole σ e2 _ _ hn, replaceCont_comp]
    · -- `e1` is evaluated first
      rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
      have h1 : nextExp (.op e1 o e2) RExp.isValue = (e', (.op · o e2) ∘ he) := by
        rw [nextExp]; simp_all
      rw [eval_op_of_not_isValue_left σ e1 e2 o hv1, e1ih (by simpa using hN.1),
        evalN_hole σ _ _ _ h1, evalN_hole σ e1 _ _ hn, replaceCont_comp]
  | ife e1 e2 e3 => sorry
  | block s e2 => sorry
  | tuple => sorry
  | arr => sorry
  | refS => sorry
  | refM => sorry
  | assign =>
    sorry
