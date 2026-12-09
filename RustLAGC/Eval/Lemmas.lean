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

theorem eval_equiv (σ : SymState) (e : RExp) (hN : e.isNormalized) : eval σ e = evalN σ e := by
  induction e with
  | v | pv | panic | loop =>
    unfold eval evalN nextExp
    simp [*]
  | not e1 ih =>
    unfold eval evalN nextExp
    induction e1 with
    | v vl =>
      induction vl with
      | b bv =>
        induction bv <;> simp [*, RExp.isValue, RExp.asValue]
      | _ => simp [*, RExp.isValue, RExp.asValue]
    | not e2 ih2 =>
      simp [*, nextExp]
      simp [*, RExp.normalize] at ih
      rw [ih]
      sorry
      sorry
    | _ => sorry
  | op o e1 e2 => sorry
  | ife e1 e2 e3 => sorry
  | block s e2 => sorry
  | tuple => sorry
  | arr => sorry
  | refS => sorry
  | refM => sorry
  | assign =>
    sorry
