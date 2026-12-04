import RustLAGC.Eval.Basic

theorem next_wf (e e' : RExp) (stop : RExp → Bool) (he : HoleExp) (res : nextExp e stop = (e', he)) :
  he e' = e := by
  induction e generalizing stop e' he with
  | v | pv | loop | panic =>
    simp [nextExp] at res
    rw [←res.right]
    simp [*]
  | not e1 ih =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · rcases h : nextExp e1 RExp.isValue with ⟨e'', he'⟩
      rw [h] at res
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
      simp [ih _ _ _ h]
  | ife e1 e2 e3 ih1 _ _ =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · rcases h : nextExp e1 RExp.isValue with ⟨e'', he'⟩
      rw [h] at res
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
      simp [ih1 _ _ _ h]
  | assign e1 e2 ih1 ih2 =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · split at res
      · rcases h : nextExp e2 RExp.isValue with ⟨e'', he'⟩
        rw [h] at res
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
        simp [ih2 _ _ _ h]
      · rcases h : nextExp e1 RExp.isAssignVal with ⟨e'', he'⟩
        rw [h] at res
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
        simp [ih1 _ _ _ h]
  | op o e1 e2 ih1 ih2 =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · split at res
      · rcases h : nextExp e1 RExp.isValue with ⟨e'', he'⟩
        rw [h] at res
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
        simp [ih1 _ _ _ h]
      · rcases h : nextExp e2 RExp.isValue with ⟨e'', he'⟩
        rw [h] at res
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
        simp [ih2 _ _ _ h]
  | refS e1 ih =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · rcases h : nextExp e1 RExp.isPlace with ⟨e'', he'⟩
      rw [h] at res
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
      simp [ih _ _ _ h]
  | refM e1 ih =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · rcases h : nextExp e1 RExp.isPlace with ⟨e'', he'⟩
      rw [h] at res
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
      simp [ih _ _ _ h]
  | tuple es ih =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · rename_i hall
      split at res
      · rename_i es1 e1 es2 hs
        rcases h : nextExp e1 stop with ⟨e'', he'⟩
        rw [h] at res
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
        simp [ih e1 (splitExprList_mem hs) _ _ _ h, splitExprList_eq hs]
      · rename_i hs
        obtain ⟨_, _, _, hs'⟩ := splitExprList_some hall
        simp [hs'] at hs
  | arr es ih =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · rename_i hall
      split at res
      · rename_i es1 e1 es2 hs
        rcases h : nextExp e1 stop with ⟨e'', he'⟩
        rw [h] at res
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
        simp [ih e1 (splitExprList_mem hs) _ _ _ h, splitExprList_eq hs]
      · rename_i hs
        obtain ⟨_, _, _, hs'⟩ := splitExprList_some hall
        simp [hs'] at hs

/-- If `nextExp` returns the identity hole, the selected expression is `e` itself. -/
theorem next_id (e e' : RExp) (stop : RExp → Bool) (res : nextExp e stop = (e', id)) : e' = e :=
  next_wf e e' stop id res
