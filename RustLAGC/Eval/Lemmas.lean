import RustLAGC.Eval.Basic
import RustLAGC.Structures.Rust.Lemmas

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

theorem eval_ife_of_not_isValue (σ : SymState) (e1 e2 e3 : RExp) (h : ¬ e1.isValue) :
    eval σ (.ife e1 e2 e3) = replaceCont (eval σ e1) (.ife · e2 e3) := by
  cases e1 <;> simp at h <;> rw [eval.eq_def]

theorem eval_block_nil_of_not_isValue (σ : SymState) (e : RExp) (h : ¬ e.isValue) :
    eval σ (.block [] e) = replaceCont (eval σ e) (.block [] ·) := by
  cases e <;> simp at h <;> rw [eval.eq_def]

theorem eval_block_decl_of_not_isValue (σ : SymState) (x : RVar) (e : RExp) (s : List RStmt) (e2 : RExp)
    (h : ¬ e.isValue) :
    eval σ (.block (.decl x e :: s) e2) = replaceCont (eval σ e) (fun y => .block (.decl x y :: s) e2) := by
  cases e <;> simp at h <;> rw [eval.eq_def]

theorem eval_block_expr_of_not_isValue (σ : SymState) (e : RExp) (s : List RStmt) (e2 : RExp)
    (h : ¬ e.isValue) :
    eval σ (.block (.expr e :: s) e2) = replaceCont (eval σ e) (fun y => .block (.expr y :: s) e2) := by
  cases e <;> simp at h <;> rw [eval.eq_def]

theorem eval_refS_of_not_isPlace (σ : SymState) (e : RExp) (h : ¬ e.isPlace) :
    eval σ (.refS e) = replaceCont (eval σ e) .refS := by
  cases e <;> simp [RExp.isPlace] at h <;> rw [eval.eq_def]

theorem eval_refM_of_not_isPlace (σ : SymState) (e : RExp) (h : ¬ e.isPlace) :
    eval σ (.refM e) = replaceCont (eval σ e) .refM := by
  cases e <;> simp [RExp.isPlace] at h <;> rw [eval.eq_def]

theorem eval_assign_of_not_isValue (σ : SymState) (e1 e2 : RExp) (h : ¬ e2.isValue) :
    eval σ (.assign e1 e2) = replaceCont (eval σ e2) (.assign e1 ·) := by
  cases e2 <;> simp at h <;> cases e1 <;> rw [eval.eq_def]

theorem eval_assign_of_not_isPlace (σ : SymState) (e1 : RExp) (vl : Val) (h : ¬ e1.isPlace) :
    eval σ (.assign e1 (.v vl)) = replaceCont (eval σ e1) (.assign · (.v vl)) := by
  cases e1 <;> simp [RExp.isPlace] at h <;> rw [eval.eq_def]

theorem eval_tuple_split (σ : SymState) (es pre post : List RExp) (e : RExp)
    (h : splitExprList es RExp.isValue = (pre, some e, post)) :
    eval σ (.tuple es) = replaceCont (eval σ e) (fun x => .tuple (pre ++ [x] ++ post)) := by
  rw [eval.eq_def]; simp only; split <;> simp_all

theorem eval_arr_split (σ : SymState) (es pre post : List RExp) (e : RExp)
    (h : splitExprList es RExp.isValue = (pre, some e, post)) :
    eval σ (.arr es) = replaceCont (eval σ e) (fun x => .arr (pre ++ [x] ++ post)) := by
  rw [eval.eq_def]; simp only; split <;> simp_all

theorem nextExp_stop_irrel (e : RExp) (stop stop' : RExp → Bool)
    (h1 : ∀ es, e ≠ .tuple es) (h2 : ∀ es, e ≠ .arr es) : nextExp e stop = nextExp e stop' := by
  cases e with
  | tuple | arr => simp_all
  | block s e => rcases s with _ | ⟨_ | _, _⟩ <;> rw [nextExp.eq_def, nextExp.eq_def]
  | _ => rw [nextExp.eq_def, nextExp.eq_def]

theorem map_normalize_eq_self {es : List RExp} (h : es.map RExp.normalize = es) :
    ∀ e ∈ es, e.normalize = e := by
  induction es <;> simp_all

/-- The element picked by `splitExprList` does not satisfy `p`. -/
theorem splitExprList_stop {es pre post : List RExp} {e : RExp} {p : RExp → Bool}
    (h : splitExprList es p = (pre, some e, post)) : p e = false := by
  fun_induction splitExprList es p generalizing pre <;> grind [splitExprList]

theorem nextExp_tuple_split (es pre post : List RExp) (e : RExp) (stop : RExp → Bool)
    (h : splitExprList es stop = (pre, some e, post)) :
    nextExp (.tuple es) stop = ((nextExp e stop).1, fun x => .tuple (pre ++ [(nextExp e stop).2 x] ++ post)) := by
  have hall : ¬ es.all stop := by
    simp only [List.all_eq_true, not_forall]
    exact ⟨e, splitExprList_mem h, by simp [splitExprList_stop h]⟩
  rw [nextExp, if_neg hall]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  rfl

theorem nextExp_arr_split (es pre post : List RExp) (e : RExp) (stop : RExp → Bool)
    (h : splitExprList es stop = (pre, some e, post)) :
    nextExp (.arr es) stop = ((nextExp e stop).1, fun x => .arr (pre ++ [(nextExp e stop).2 x] ++ post)) := by
  have hall : ¬ es.all stop := by
    simp only [List.all_eq_true, not_forall]
    exact ⟨e, splitExprList_mem h, by simp [splitExprList_stop h]⟩
  rw [nextExp, if_neg hall]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  rfl

theorem tuple_isNormalized {es : List RExp} (h : (RExp.tuple es).isNormalized) :
    (∀ e ∈ es, e.isNormalized) ∧ ¬ es.all RExp.isValue := by
  simp only [RExp.isNormalized, decide_eq_true_eq] at *
  rw [RExp.normalize] at h
  simp only [List.attach_map_val (f := RExp.normalize)] at h
  split at h
  · cases h
  · rename_i hm
    injection h with h
    refine ⟨map_normalize_eq_self h, fun hall => ?_⟩
    rw [h, RExp.mapM_asValue_of_all_isValue _ hall] at hm
    cases hm

theorem arr_isNormalized {es : List RExp} (h : (RExp.arr es).isNormalized) :
    (∀ e ∈ es, e.isNormalized) ∧ ¬ es.all RExp.isValue := by
  simp only [RExp.isNormalized, decide_eq_true_eq] at *
  rw [RExp.normalize] at h
  simp only [List.attach_map_val (f := RExp.normalize)] at h
  split at h
  · cases h
  · rename_i hm
    injection h with h
    refine ⟨map_normalize_eq_self h, fun hall => ?_⟩
    rw [h, RExp.mapM_asValue_of_all_isValue _ hall] at hm
    cases hm

/-- Assignable expressions (`isAssignExp`) are exactly the assignable values (`isAssignVal`). -/
theorem RExp.isAssignExp_eq_isAssignVal (e : RExp) : e.isAssignExp = e.isAssignVal := by
  induction e with
  | tuple es ih | arr es ih =>
    rw [RExp.isAssignExp.eq_def, RExp.isAssignVal.eq_def]
    simp only [RExp.isPlaceExp, RExp.isPlace, Bool.false_or]
    exact Bool.eq_iff_iff.mpr (by simp [List.all_eq_true]; exact forall₂_congr fun e he => by rw [ih e he])
  | _ => rw [RExp.isAssignExp.eq_def, RExp.isAssignVal.eq_def]; rfl

/--
  `eval` and `evalN` agree on well-formed, normalized expressions, except for assignments to a
  tuple or array of places; see the counterexample `eval_ne_evalN_assign_tuple` below.
-/
theorem eval_equiv (σ : SymState) (e : RExp) (hEWF : e.wf) (hN : e.isNormalized) : eval σ e = evalN σ e := by
  match e with
  | .v _ | .x _ | .panic | .loop _ _ =>
    unfold eval evalN nextExp
    simp [*]
  | .not e1 =>
    by_cases hv : e1.isValue
    · obtain ⟨vl, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
      unfold eval evalN nextExp
      cases vl with
      | b bv => cases bv <;> simp [RExp.isValue, RExp.asValue]
      | _ => simp [RExp.isValue, RExp.asValue]
    · have hN1 : e1.isNormalized := by simpa [RExp.normalize] using hN
      rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
      have h1 : nextExp (.not e1) RExp.isValue = (e', .not ∘ he) := by
        rw [nextExp]; simp_all
      rw [eval_not_of_not_isValue σ e1 hv, eval_equiv σ e1 (by simp_all) hN1, evalN_hole σ _ _ _ h1,
        evalN_hole σ e1 _ _ hn, replaceCont_comp]
  | .op e1 o e2 =>
    simp only [RExp.isNormalized, RExp.normalize, RExp.op.injEq, true_and, decide_eq_true_eq] at hN
    by_cases hv1 : e1.isValue
    · obtain ⟨vl1, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
      by_cases hv2 : e2.isValue
      · obtain ⟨vl2, rfl⟩ : ∃ vl, e2 = .v vl := by cases e2 <;> simp_all
        unfold eval evalN nextExp
        cases o <;> cases vl1 <;> cases vl2 <;> simp
      · rcases hn : nextExp e2 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.op (.v vl1) o e2) RExp.isValue = (e', (.op (.v vl1) o ·) ∘ he) := by
          rw [nextExp]; simp_all
        rw [eval_op_of_not_isValue_right σ vl1 e2 o hv2, eval_equiv σ e2 (by simp_all) (by simpa using hN.2),
          evalN_hole σ _ _ _ h1, evalN_hole σ e2 _ _ hn, replaceCont_comp]
    · rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
      have h1 : nextExp (.op e1 o e2) RExp.isValue = (e', (.op · o e2) ∘ he) := by
        rw [nextExp]; simp_all
      rw [eval_op_of_not_isValue_left σ e1 e2 o hv1, eval_equiv σ e1 (by simp_all) (by simpa using hN.1),
        evalN_hole σ _ _ _ h1, evalN_hole σ e1 _ _ hn, replaceCont_comp]
  | .ife e1 e2 e3 =>
    simp only [RExp.isNormalized, RExp.normalize, RExp.ife.injEq, decide_eq_true_eq] at hN
    by_cases hv : e1.isValue
    · obtain ⟨vl, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
      unfold eval evalN nextExp
      cases vl with
      | b bv => cases bv <;> simp
      | _ => simp
    · rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
      have h1 : nextExp (.ife e1 e2 e3) RExp.isValue = (e', (.ife · e2 e3) ∘ he) := by
        rw [nextExp]; simp_all
      rw [eval_ife_of_not_isValue σ e1 e2 e3 hv, eval_equiv σ e1 (by simp_all) (by simpa using hN.1),
        evalN_hole σ _ _ _ h1, evalN_hole σ e1 _ _ hn, replaceCont_comp]
  | .block [] e1 =>
    simp only [RExp.isNormalized, RExp.normalize, List.map_nil, RExp.block.injEq, true_and,
      decide_eq_true_eq] at hN
    by_cases hv : e1.isValue
    · obtain ⟨vl, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
      unfold eval evalN nextExp
      simp
    · rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
      have h1 : nextExp (.block [] e1) RExp.isValue = (e', (.block [] ·) ∘ he) := by
        rw [nextExp]; simp_all
      rw [eval_block_nil_of_not_isValue σ e1 hv, eval_equiv σ e1 (by simp_all) (by simpa using hN),
        evalN_hole σ _ _ _ h1, evalN_hole σ e1 _ _ hn, replaceCont_comp]
  | .block (.decl x e0 :: s) e2 =>
    have hN0 : e0.isNormalized := by
      simp only [RExp.isNormalized, RExp.normalize, List.map_cons, RStmt.normalize, RExp.block.injEq,
        List.cons.injEq, RStmt.decl.injEq, true_and, decide_eq_true_eq] at hN ⊢
      exact hN.1.1
    by_cases hv : e0.isValue
    · obtain ⟨vl, rfl⟩ : ∃ vl, e0 = .v vl := by cases e0 <;> simp_all
      unfold eval evalN nextExp
      simp
    · rcases hn : nextExp e0 RExp.isValue with ⟨e', he⟩
      have h1 : nextExp (.block (.decl x e0 :: s) e2) RExp.isValue
          = (e', fun y => .block (.decl x (he y) :: s) e2) := by
        rw [nextExp]; simp_all
      rw [eval_block_decl_of_not_isValue σ x e0 s e2 hv, eval_equiv σ e0 (by simp_all) hN0,
        evalN_hole σ _ _ _ h1, evalN_hole σ e0 _ _ hn, replaceCont_comp]
      rfl
  | .block (.expr e0 :: s) e2 =>
    have hN0 : e0.isNormalized := by
      simp only [RExp.isNormalized, RExp.normalize, List.map_cons, RStmt.normalize, RExp.block.injEq,
        List.cons.injEq, RStmt.expr.injEq, decide_eq_true_eq] at hN ⊢
      exact hN.1.1
    by_cases hv : e0.isValue
    · obtain ⟨vl, rfl⟩ : ∃ vl, e0 = .v vl := by cases e0 <;> simp_all
      unfold eval evalN nextExp
      simp
    · rcases hn : nextExp e0 RExp.isValue with ⟨e', he⟩
      have h1 : nextExp (.block (.expr e0 :: s) e2) RExp.isValue
          = (e', fun y => .block (.expr (he y) :: s) e2) := by
        rw [nextExp]; simp_all
      rw [eval_block_expr_of_not_isValue σ e0 s e2 hv, eval_equiv σ e0 (by simp_all) hN0,
        evalN_hole σ _ _ _ h1, evalN_hole σ e0 _ _ hn, replaceCont_comp]
      rfl
  | .tuple es =>
    obtain ⟨hNs, hall⟩ := tuple_isNormalized hN
    obtain ⟨pre, e1, post, hs⟩ := splitExprList_some hall
    have hmem : e1 ∈ es := splitExprList_mem hs
    rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
    have h1 : nextExp (.tuple es) RExp.isValue = (e', fun x => .tuple (pre ++ [he x] ++ post)) := by
      rw [nextExp_tuple_split es pre post e1 _ hs, hn]
    rw [eval_tuple_split σ es pre post e1 hs, eval_equiv σ e1 (by simp_all) (hNs e1 hmem),
      evalN_hole σ _ _ _ h1, evalN_hole σ e1 _ _ hn, replaceCont_comp]
    rfl
  | .arr es =>
    obtain ⟨hNs, hall⟩ := arr_isNormalized hN
    obtain ⟨pre, e1, post, hs⟩ := splitExprList_some hall
    have hmem : e1 ∈ es := splitExprList_mem hs
    rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
    have h1 : nextExp (.arr es) RExp.isValue = (e', fun x => .arr (pre ++ [he x] ++ post)) := by
      rw [nextExp_arr_split es pre post e1 _ hs, hn]
    rw [eval_arr_split σ es pre post e1 hs, eval_equiv σ e1 (by simp_all) (hNs e1 hmem),
      evalN_hole σ _ _ _ h1, evalN_hole σ e1 _ _ hn, replaceCont_comp]
    rfl
  | .refS e1 =>
    by_cases hp : e1.isPlace
    · obtain ⟨y, rfl⟩ : ∃ y, e1 = .x y := by cases e1 <;> simp_all [RExp.isPlace]
      unfold eval evalN nextExp
      simp [RExp.isPlace]
    · -- `wf` only allows references to places
      exfalso; cases e1 <;> simp_all [RExp.isPlaceExp, RExp.isPlace]
  | .refM e1 =>
    by_cases hp : e1.isPlace
    · obtain ⟨y, rfl⟩ : ∃ y, e1 = .x y := by cases e1 <;> simp_all [RExp.isPlace]
      unfold eval evalN nextExp
      simp [RExp.isPlace]
    · -- `wf` only allows references to places
      exfalso; cases e1 <;> simp_all [RExp.isPlaceExp, RExp.isPlace]
  | .assign ae e2 =>
    simp only [RExp.isNormalized, RExp.normalize, RExp.assign.injEq, decide_eq_true_eq] at hN
    by_cases hv : e2.isValue
    · obtain ⟨vl, rfl⟩ : ∃ vl, e2 = .v vl := by cases e2 <;> simp_all
      by_cases ha : ae.isAssignVal
      · cases ae with
        | x y =>
          have hx : (RExp.x y).isAssignVal = true := by rw [RExp.isAssignVal.eq_def]; rfl
          unfold eval evalN nextExp
          simp [hx]
        | tuple es | arr es =>
          -- false: see the counterexample `eval_ne_evalN_assign_tuple`
          -- (`evalN` hits the `unreachable` panic, while `eval` evaluates the tuple)
          sorry
        | _ => rw [RExp.isAssignVal.eq_def] at ha; simp [RExp.isPlace] at ha
      · -- `wf` only allows assignments to assignable expressions
        exfalso
        simp only [RExp.wf, decide_eq_true_eq, RExp.isAssignExp_eq_isAssignVal] at hEWF
        exact ha hEWF.1
    · rcases hn : nextExp e2 RExp.isValue with ⟨e', he⟩
      have h1 : nextExp (.assign ae e2) RExp.isValue = (e', (.assign ae ·) ∘ he) := by
        rw [nextExp]; simp_all
      rw [eval_assign_of_not_isValue σ ae e2 hv, eval_equiv σ e2 (by simp_all) (by simpa using hN.2),
        evalN_hole σ _ _ _ h1, evalN_hole σ e2 _ _ hn, replaceCont_comp]
termination_by e

/-! ### Counterexamples to `eval_equiv` -/

/-- `(a,) = 1`: `nextExp` treats `(a,)` as an assignable value, so `evalN` hits the `unreachable` panic, while `eval` evaluates `a`. -/
theorem eval_ne_evalN_assign_tuple (σ : SymState) : eval σ (.assign (.tuple [.x "a"]) (.v (.z 1))) ≠ evalN σ (.assign (.tuple [.x "a"]) (.v (.z 1))) := by
  rw [eval_assign_of_not_isPlace σ _ _ (by simp [RExp.isPlace]),
    eval_tuple_split σ _ [] [] (.x "a") (by simp [splitExprList])]
  rw [evalN]; simp [nextExp, replaceCont, eval.eq_def, RExp.isAssignVal, RExp.isPlace]
  rw [show (default : Set ContTr) = ∅ from rfl]; simp

/-- The counterexample `(a,) = 1` is well-formed and normalized, so `eval_equiv` cannot drop that `sorry`. -/
example : (RExp.assign (.tuple [.x "a"]) (.v (.z 1))).wf ∧
    (RExp.assign (.tuple [.x "a"]) (.v (.z 1))).isNormalized := by
  constructor
  · simp [RExp.isAssignExp, RExp.isPlaceExp]
  · simp [RExp.normalize]
