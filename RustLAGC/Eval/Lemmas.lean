import RustLAGC.Eval.Basic
import RustLAGC.Eval.Old
import RustLAGC.Structures.Rust.Lemmas

/-- The hole returned by `nextExp` plugs the selected subexpression back into the original. -/
theorem next_wf (e e' : RExp) (stop : RExp → Bool) (he : HoleExp)
    (res : nextExp e stop = (e', he))
    : he e' = e := by
  fun_induction nextExp e stop generalizing e' he with
  -- `tuple`/`arr`: the unreachable `panic!` branch contradicts `splitExprList_some`
  | case33 _ _ hall _ _ hs | case36 _ _ hall _ _ hs | case44 _ _ _ hall _ _ hs =>
    obtain ⟨_, _, _, hs'⟩ := splitExprList_some hall
    simp [hs'] at hs
  -- `tuple`/`arr`: recursing into the split-off element
  | case32 _ _ _ _ _ _ hs _ _ _ hn ih | case35 _ _ _ _ _ _ hs _ _ _ hn ih
  | case43 _ _ _ _ _ _ _ hs _ _ _ hn ih =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
    simp [ih _ _ hn, ← splitExprList_eq hs]
  -- `block` and `lframe` without a jump in evaluation position
  | case7 _ _ _ _ _ _ hn _ ih | case10 _ _ _ _ _ _ _ _ _ hn _ ih
  | case13 _ _ _ _ _ _ _ _ hn _ ih | case22 _ _ _ _ _ _ _ hn _ ih =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
    simp [ih _ _ hn]
  -- all other cases: either the identity hole, or a single recursive call
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
    first | rfl | (rename_i hn ih; simp [ih _ _ hn])

/-- If `nextExp` returns the identity hole, the selected expression is `e` itself. -/
theorem next_id (e e' : RExp) (stop : RExp → Bool) (res : nextExp e stop = (e', id))
    : e' = e :=
  next_wf e e' stop id res

/-- If `nextExp` finds a `return` or a `break`, then its argument is a value. -/
theorem nextExp_jump_isValue (e : RExp) (stop : RExp → Bool)
    : (∀ a, (nextExp e stop).1 = .ret a → a.isValue)
      ∧ ∀ l a, (nextExp e stop).1 = .brk l a → a.isValue := by
  fun_induction nextExp e stop with
  | case33 _ _ hall _ _ hs | case36 _ _ hall _ _ hs | case44 _ _ _ hall _ _ hs =>
    obtain ⟨_, _, _, hs'⟩ := splitExprList_some hall
    simp [hs'] at hs
  | _ => simp_all

/-- The expression selected by `nextExp` is no larger than the input. -/
theorem nextExp_fst_size {e e' : RExp} {stop : RExp → Bool} {he : HoleExp}
    (h : nextExp e stop = (e', he))
    : sizeOf e' ≤ sizeOf e := by
  have := (nextExp_sizeOf e stop).1
  rwa [h] at this

/-- If `nextExp` stops at `e` itself, its hole is the identity. -/
theorem nextExp_self_hole (e : RExp) (stop : RExp → Bool) (h : (nextExp e stop).1 = e)
    : (nextExp e stop).2 = id := by
  fun_induction nextExp e stop <;> simp_all
  all_goals exfalso
  all_goals first
    | (have h1 := nextExp_fst_size ‹nextExp _ _ = _›; simp at h1; omega)
    | (have h1 := nextExp_fst_size ‹nextExp _ _ = _›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ _›
       simp at h1; omega)
    | (obtain ⟨_, _, _, h'⟩ := splitExprList_some (by simpa using ‹∃ x, x ∈ _ ∧ _›); simp_all)
    | (obtain ⟨x, hx, hv⟩ := ‹∃ x, x ∈ _ ∧ _›
       obtain ⟨_, _, _, h'⟩ := splitExprList_some (p := RExp.isValue) fun hall => by
         have := List.all_eq_true.mp hall x hx
         cases x <;> simp_all [RExp.isValue]
       simp_all)

/-- `replaceCont` with the identity changes nothing. -/
@[simp]
theorem replaceCont_id (T : Set ContTr) : replaceCont T id = T := by
  simp [replaceCont]

/-- Two `replaceCont`s compose. -/
theorem replaceCont_comp (T : Set ContTr) (f g : RExp → RExp)
    : replaceCont (replaceCont T g) f = replaceCont T (f ∘ g) := by
  simp [replaceCont, Set.image_image]

/-- One unfolding of `eval`: evaluate the selected subexpression and plug the result into the hole. -/
theorem eval_hole {used : Used} (σ : SymState) (e e' : RExp) (he : HoleExp)
    (h : nextExp e RExp.isValue = (e', he))
    : eval σ e used = replaceCont (eval σ e' used) he := by
  by_cases hid : e' = e
  · subst hid
    have := nextExp_self_hole e' RExp.isValue (by simp [h])
    simp [h] at this
    simp [this]
  · rw [eval]
    split
    rename_i e'' he'' h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h'.symm.trans h)
    simp [hid]

/-- If `nextExp` selects `e` itself, `eval` is the base step `evalBase`. -/
theorem eval_of_nextExp_self {used : Used} (σ : SymState) (e : RExp) (he : HoleExp)
    (h : nextExp e RExp.isValue = (e, he))
    : eval σ e used = evalBase σ e used := by
  rw [eval]
  split
  rename_i e'' he'' h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h'.symm.trans h)
  simp

/-- If `nextExp` selects `e` itself, `e` is the redex and the hole is the identity. -/
theorem decompose_self (e : RExp) (he : HoleExp) (h : nextExp e RExp.isValue = (e, he))
    : decompose e = (e, id) := by
  rw [decompose]; split; rename_i e'' he'' h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h'.symm.trans h)
  simp

/-- Otherwise `decompose` continues in the selected subexpression and composes the holes. -/
theorem decompose_step (e e' : RExp) (he : HoleExp)
    (h : nextExp e RExp.isValue = (e', he)) (hid : e' ≠ e)
    : decompose e = ((decompose e').1, he ∘ (decompose e').2) := by
  conv_lhs => rw [decompose]
  split; rename_i e'' he'' h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h'.symm.trans h)
  simp [hid]

private theorem sizeOf_lt_of_nextExp {e e' : RExp} {he : HoleExp}
    (h : nextExp e RExp.isValue = (e', he)) (hid : e' ≠ e)
    : sizeOf e' < sizeOf e := by
  have := (nextExp_sizeOf e RExp.isValue).2
  rw [h] at this
  exact this.resolve_left hid

/-- `eval` is the base step on the redex, plugged into the hole: `eval σ e = replaceCont (evalBase σ r) H`. -/
theorem eval_decompose {used : Used} (σ : SymState) (e : RExp)
    : eval σ e used = replaceCont (evalBase σ (decompose e).1 used) (decompose e).2 := by
  rcases hn : nextExp e RExp.isValue with ⟨e', he⟩
  by_cases hid : e' = e
  · subst hid
    rw [eval_of_nextExp_self σ e' he hn, decompose_self e' he hn]
    simp
  · have := sizeOf_lt_of_nextExp hn hid
    rw [eval_hole σ e e' he hn, eval_decompose σ e', decompose_step e e' he hn hid,
      replaceCont_comp]
termination_by sizeOf e

/-- Plugging the redex back into its hole gives the original expression. -/
theorem decompose_wf (e : RExp) : (decompose e).2 (decompose e).1 = e := by
  rcases hn : nextExp e RExp.isValue with ⟨e', he⟩
  by_cases hid : e' = e
  · subst hid
    simp [decompose_self e' he hn]
  · have := sizeOf_lt_of_nextExp hn hid
    rw [decompose_step e e' he hn hid]
    simp [decompose_wf e', next_wf e e' _ he hn]
termination_by sizeOf e

/-- The redex found by `decompose` is one that `nextExp` selects itself. -/
theorem decompose_redex (e : RExp)
    : (nextExp (decompose e).1 RExp.isValue).1 = (decompose e).1 := by
  rcases hn : nextExp e RExp.isValue with ⟨e', he⟩
  by_cases hid : e' = e
  · subst hid
    simp [decompose_self e' he hn, hn]
  · have := sizeOf_lt_of_nextExp hn hid
    rw [decompose_step e e' he hn hid]
    exact decompose_redex e'
termination_by sizeOf e

/-- Membership in `eval`: a continuation trace of `e` is a base-step result plugged into the hole. -/
theorem mem_eval_iff {used : Used} (σ : SymState) (e : RExp) (τ : SymTrace) (e' : RExp)
    : (τ, ⟨e'⟩) ∈ eval σ e used
      ↔ ∃ e₀, (τ, ⟨e₀⟩) ∈ evalBase σ (decompose e).1 used ∧ (decompose e).2 e₀ = e' := by
  rw [eval_decompose]
  simp only [replaceCont, Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨τ', ⟨e₀⟩⟩, hmem, rfl, h⟩
    exact ⟨e₀, hmem, ContMarker.mk.inj h⟩
  · rintro ⟨e₀, hmem, rfl⟩
    exact ⟨(τ, ⟨e₀⟩), hmem, rfl, rfl⟩

/-- Rule (43), generalized: a break in evaluation position leaves the innermost loop frame around it. -/
theorem eval_lframe_brk {used : Used} (σ : SymState) (lbl lbl' : Label)
    (body e : RExp) (vl : Val) (h : (nextExp e RExp.isValue).1 = .brk lbl' (.v vl))
    : eval σ (.lframe lbl body e) used
      = if lbl = lbl' then
          {(SymTrace.singleton σ, ⟨.v vl⟩)}
        else
          {(SymTrace.singleton σ, ⟨.brk lbl' (.v vl)⟩)} := by
  have hv : ¬ e.isValue := by intro hv; cases e <;> simp_all [nextExp]
  rw [eval_of_nextExp_self σ _ id (by rw [nextExp]; simp only [hv, h]; simp)]
  cases e <;> simp at hv <;> simp only [evalBase, h] <;> simp

/-- Rule (44), generalized: a continue restarts its own loop and leaves the frames of all others. -/
theorem eval_lframe_cont {used : Used} (σ : SymState) (lbl lbl' : Label)
    (body e : RExp) (h : (nextExp e RExp.isValue).1 = .cont lbl')
    : eval σ (.lframe lbl body e) used
      = if lbl = lbl' then
          {(SymTrace.singleton σ, ⟨.loop lbl body⟩)}
        else
          {(SymTrace.singleton σ, ⟨.cont lbl'⟩)} := by
  have hv : ¬ e.isValue := by intro hv; cases e <;> simp_all [nextExp]
  rw [eval_of_nextExp_self σ _ id (by rw [nextExp]; simp only [hv, h]; simp)]
  cases e <;> simp at hv <;> simp only [evalBase, h] <;> simp

/-- `eval` on `.not e` for a non-value `e` evaluates `e` and wraps the result in `.not`. -/
theorem evalOld_not_of_not_isValue {used : Used} (σ : SymState) (e : RExp)
    (h : ¬ e.isValue)
    : evalOld σ (.not e) used = replaceCont (evalOld σ e used) .not := by
  cases e <;> simp at h <;> rw [evalOld.eq_def]

/-- `eval` on `.ret e` for a non-value `e` evaluates `e` and wraps the result in `.ret`. -/
theorem evalOld_ret_of_not_isValue {used : Used} (σ : SymState) (e : RExp)
    (h : ¬ e.isValue)
    : evalOld σ (.ret e) used = replaceCont (evalOld σ e used) .ret := by
  cases e <;> simp at h <;> rw [evalOld.eq_def]

/-- `eval` on `.op e1 o e2` with a non-value `e1` evaluates `e1` first. -/
theorem evalOld_op_of_not_isValue_left {used : Used} (σ : SymState) (e1 e2 : RExp)
    (o : ROp) (h : ¬ e1.isValue)
    : evalOld σ (.op e1 o e2) used = replaceCont (evalOld σ e1 used) (.op · o e2) := by
  cases e1 <;> simp at h <;> cases o <;> rw [evalOld.eq_def]

/-- `eval` on `.op (.v v1) o e2` with a non-value `e2` evaluates `e2`. -/
theorem evalOld_op_of_not_isValue_right {used : Used} (σ : SymState) (v1 : Val)
    (e2 : RExp) (o : ROp) (h : ¬ e2.isValue)
    : evalOld σ (.op (.v v1) o e2) used
      = replaceCont (evalOld σ e2 used) (.op (.v v1) o ·) := by
  cases e2 <;> simp at h <;> cases o <;> cases v1 <;> rw [evalOld.eq_def]

theorem evalOld_ife_of_not_isValue {used : Used} (σ : SymState) (e1 e2 e3 : RExp)
    (h : ¬ e1.isValue)
    : evalOld σ (.ife e1 e2 e3) used
      = replaceCont (evalOld σ e1 used) (.ife · e2 e3) := by
  cases e1 <;> simp at h <;> rw [evalOld.eq_def]

theorem isBreakValOrContinue_cases {e : RExp} (h : e.isBreakValOrContinue)
    : (∃ lbl vl, e = .brk lbl (.v vl)) ∨ ∃ lbl, e = .cont lbl := by
  cases e with
  | brk lbl e1 => cases e1 <;> simp_all
  | _ => simp_all

/-- Without a break or continue in evaluation position, `evalOld` evaluates the loop frame's body. -/
theorem evalOld_lframe_of_not_jump {used : Used} (σ : SymState) (lbl : Label)
    (body e : RExp) (h : ¬ e.isValue)
    (h' : ¬ (nextExp e RExp.isValue).1.isBreakValOrContinue)
    : evalOld σ (.lframe lbl body e) used
      = replaceCont (evalOld σ e used) (.lframe lbl body ·) := by
  have : evalOld σ (.lframe lbl body e) used = match (nextExp e RExp.isValue).1 with
    | .brk lbl' (.v vl) =>
        if lbl == lbl' then {(SymTrace.singleton σ, ⟨.v vl⟩)} else {(SymTrace.singleton σ, ⟨.brk lbl' (.v vl)⟩)}
    | .cont lbl' =>
        if lbl == lbl' then {(SymTrace.singleton σ, ⟨.loop lbl body⟩)} else {(SymTrace.singleton σ, ⟨.cont lbl'⟩)}
    | _ => replaceCont (evalOld σ e used) (.lframe lbl body ·) := by
    cases e <;> simp at h <;> rw [evalOld.eq_def] <;> rfl
  rw [this]
  split <;> simp_all

/-- With a break or continue in evaluation position, `evalOld` and `evalBase` agree on the loop frame. -/
theorem evalOld_lframe_of_jump {used : Used} (σ : SymState) (lbl : Label)
    (body e : RExp) (h : ¬ e.isValue)
    (h' : (nextExp e RExp.isValue).1.isBreakValOrContinue)
    : evalOld σ (.lframe lbl body e) used = evalBase σ (.lframe lbl body e) used := by
  rcases isBreakValOrContinue_cases h' with ⟨lbl', vl, hj⟩ | ⟨lbl', hj⟩ <;>
    (cases e <;> simp at h <;> rw [evalOld.eq_def, evalBase.eq_def] <;> simp only [hj])

theorem evalOld_block_nil_of_not_isValue {used : Used} (σ : SymState) (e : RExp)
    (xs : List RVar) (h : ¬ e.isValue) (h' : ¬ (nextExp e RExp.isValue).1.leavesBlock)
    : evalOld σ (.block [] e xs) used
      = replaceCont (evalOld σ e used) (.block [] · xs) := by
  cases e <;> simp at h <;> rw [evalOld.eq_def] <;> simp only [ite_eq_right h']

/-- If a jump or a panic is evaluated next, `evalOld` and `evalBase` agree on the block around it. -/
theorem evalOld_block_of_leavesBlock {used : Used} (σ : SymState) (s : List RStmt)
    (e : RExp) (xs : List RVar)
    (h : (nextExp (RExp.blockHead s e) RExp.isValue).1.leavesBlock)
    : evalOld σ (.block s e xs) used = evalBase σ (.block s e xs) used := by
  have hv : ∀ v, RExp.blockHead s e ≠ .v v := by
    intro v hv; rw [hv] at h; simp [nextExp] at h
  rcases s with _ | ⟨a | ⟨_, a⟩, s⟩
  · cases e <;> first
      | exact absurd rfl (hv _)
      | (rw [evalOld.eq_def, evalBase.eq_def]; simp only [RExp.blockHead] at h ⊢; simp only [h, ite_true])
  all_goals
    cases a <;> first
      | exact absurd rfl (hv _)
      | (rw [evalOld.eq_def, evalBase.eq_def]; simp only [RExp.blockHead] at h ⊢; simp only [h, ite_true])

theorem evalOld_block_decl_of_not_isValue {used : Used} (σ : SymState) (x : RVar)
    (e : RExp) (s : List RStmt) (e2 : RExp) (xs : List RVar) (h : ¬ e.isValue)
    (h' : ¬ (nextExp e RExp.isValue).1.leavesBlock)
    : evalOld σ (.block (.decl x e :: s) e2 xs) used
      = replaceCont (evalOld σ e used) (fun y => .block (.decl x y :: s) e2 xs) := by
  cases e <;> simp at h <;> rw [evalOld.eq_def] <;> simp only [ite_eq_right h']

theorem evalOld_block_expr_of_not_isValue {used : Used} (σ : SymState) (e : RExp)
    (s : List RStmt) (e2 : RExp) (xs : List RVar) (h : ¬ e.isValue)
    (h' : ¬ (nextExp e RExp.isValue).1.leavesBlock)
    : evalOld σ (.block (.expr e :: s) e2 xs) used
      = replaceCont (evalOld σ e used) (fun y => .block (.expr y :: s) e2 xs) := by
  cases e <;> simp at h <;> rw [evalOld.eq_def] <;> simp only [ite_eq_right h']

theorem evalOld_tplField_of_not_isValue {used : Used} (σ : SymState) (e : RExp)
    (n : Nat) (h : ¬ e.isValue)
    : evalOld σ (.tplField e n) used
      = replaceCont (evalOld σ e used) (.tplField · n) := by
  cases e <;> simp at h <;> rw [evalOld.eq_def]

theorem evalOld_mtch_of_not_isValue {used : Used} (σ : SymState) (e : RExp)
    (arms : List RArm) (h : ¬ e.isValue)
    : evalOld σ (.mtch e arms) used = replaceCont (evalOld σ e used) (.mtch · arms) := by
  cases e <;> simp at h <;> rw [evalOld.eq_def]

theorem evalOld_brk_of_not_isValue {used : Used} (σ : SymState) (lbl : Label)
    (e : RExp) (h : ¬ e.isValue)
    : evalOld σ (.brk lbl e) used = replaceCont (evalOld σ e used) (.brk lbl ·) := by
  cases e <;> simp at h <;> rw [evalOld.eq_def]

theorem evalOld_refS_of_not_isPlace {used : Used} (σ : SymState) (e : RExp)
    (h : ¬ e.isPlace)
    : evalOld σ (.refS e) used = replaceCont (evalOld σ e used) .refS := by
  cases e <;> simp [RExp.isPlace] at h <;> rw [evalOld.eq_def]

theorem evalOld_refM_of_not_isPlace {used : Used} (σ : SymState) (e : RExp)
    (h : ¬ e.isPlace)
    : evalOld σ (.refM e) used = replaceCont (evalOld σ e used) .refM := by
  cases e <;> simp [RExp.isPlace] at h <;> rw [evalOld.eq_def]

theorem evalOld_assign_of_not_isValue {used : Used} (σ : SymState) (e1 e2 : RExp)
    (h : ¬ e2.isValue)
    : evalOld σ (.assign e1 e2) used
      = replaceCont (evalOld σ e2 used) (.assign e1 ·) := by
  cases e2 <;> simp at h <;> cases e1 <;> rw [evalOld.eq_def]

theorem evalOld_assign_of_not_isAssignVal {used : Used} (σ : SymState) (e1 : RExp)
    (vl : Val) (h : ¬ e1.isAssignVal)
    : evalOld σ (.assign e1 (.v vl)) used
      = replaceCont (evalOld σ e1 used) (.assign · (.v vl)) := by
  cases e1 <;>
    (try (rw [RExp.isAssignVal.eq_def] at h; simp [RExp.isPlace] at h; done)) <;>
    rw [evalOld.eq_def] <;> simp [h]

theorem evalOld_index_of_not_isValue_left {used : Used} (σ : SymState)
    (e1 e2 : RExp) (h : ¬ e1.isValue)
    : evalOld σ (.index e1 e2) used = replaceCont (evalOld σ e1 used) (.index · e2) := by
  cases e1 <;> simp at h <;> rw [evalOld.eq_def]

theorem evalOld_index_of_not_isValue_right {used : Used} (σ : SymState) (v1 : Val)
    (e2 : RExp) (h : ¬ e2.isValue)
    : evalOld σ (.index (.v v1) e2) used
      = replaceCont (evalOld σ e2 used) (.index (.v v1) ·) := by
  cases e2 <;> simp at h <;> cases v1 <;> rw [evalOld.eq_def]

theorem evalOld_enumerate_of_not_isValue {used : Used} (σ : SymState) (e : RExp)
    (n : Nat) (h : ¬ e.isValue)
    : evalOld σ (.enumerate e n) used
      = replaceCont (evalOld σ e used) (.enumerate · n) := by
  cases e <;> simp at h <;> rw [evalOld.eq_def]

theorem evalOld_tuple_split {used : Used} (σ : SymState) (es pre post : List RExp)
    (e : RExp) (h : splitExprList es RExp.isValue = (pre, some e, post))
    : evalOld σ (.tuple es) used
      = replaceCont (evalOld σ e used) (fun x => .tuple (pre ++ [x] ++ post)) := by
  rw [evalOld.eq_def]; simp only; split <;> simp_all

theorem evalOld_arr_split {used : Used} (σ : SymState) (es pre post : List RExp)
    (e : RExp) (h : splitExprList es RExp.isValue = (pre, some e, post))
    : evalOld σ (.arr es) used
      = replaceCont (evalOld σ e used) (fun x => .arr (pre ++ [x] ++ post)) := by
  rw [evalOld.eq_def]; simp only; split <;> simp_all

theorem evalOld_call_split {used : Used} (σ : SymState) (foo : String)
    (es pre post : List RExp) (e : RExp)
    (h : splitExprList es RExp.isValue = (pre, some e, post))
    : evalOld σ (.call foo es) used
      = replaceCont (evalOld σ e used) (fun x => .call foo (pre ++ [x] ++ post)) := by
  rw [evalOld.eq_def]; simp only; split <;> simp_all

theorem nextExp_stop_irrel (e : RExp) (stop stop' : RExp → Bool)
    (h1 : ∀ es, e ≠ .tuple es) (h2 : ∀ es, e ≠ .arr es) (h3 : ∀ e1 e2, e ≠ .index e1 e2)
    : nextExp e stop = nextExp e stop' := by
  cases e with
  | tuple | arr | index => simp_all
  | block s e xs => rcases s with _ | ⟨_ | _, _⟩ <;> rw [nextExp.eq_def, nextExp.eq_def]
  | _ => rw [nextExp.eq_def, nextExp.eq_def]

theorem map_normalize_eq_self {es : List RExp} (h : es.map RExp.normalize = es)
    : ∀ e ∈ es, e.normalize = e := by
  induction es <;> simp_all

/-- The element picked by `splitExprList` does not satisfy `p`. -/
theorem splitExprList_stop {es pre post : List RExp} {e : RExp} {p : RExp → Bool}
    (h : splitExprList es p = (pre, some e, post))
    : p e = false := by
  fun_induction splitExprList es p generalizing pre <;> grind [splitExprList]

theorem nextExp_tuple_split (es pre post : List RExp) (e : RExp) (stop : RExp → Bool)
    (h : splitExprList es stop = (pre, some e, post))
    : nextExp (.tuple es) stop
      = (
        (nextExp e stop).1,
        fun x => .tuple (pre ++ [(nextExp e stop).2 x] ++ post)
      ) := by
  have hall : ¬ es.all stop := by
    simp only [List.all_eq_true, not_forall]
    exact ⟨e, splitExprList_mem h, by simp [splitExprList_stop h]⟩
  rw [nextExp, ite_eq_right hall]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  rfl

theorem nextExp_arr_split (es pre post : List RExp) (e : RExp) (stop : RExp → Bool)
    (h : splitExprList es stop = (pre, some e, post))
    : nextExp (.arr es) stop
      = ((nextExp e stop).1, fun x => .arr (pre ++ [(nextExp e stop).2 x] ++ post)) := by
  have hall : ¬ es.all stop := by
    simp only [List.all_eq_true, not_forall]
    exact ⟨e, splitExprList_mem h, by simp [splitExprList_stop h]⟩
  rw [nextExp, ite_eq_right hall]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  rfl

theorem nextExp_call_split (foo : String) (es pre post : List RExp) (e : RExp)
    (stop : RExp → Bool) (h : splitExprList es RExp.isValue = (pre, some e, post))
    : nextExp (.call foo es) stop
      = (
        (nextExp e RExp.isValue).1,
        fun x => .call foo (pre ++ [(nextExp e RExp.isValue).2 x] ++ post)
      ) := by
  have hall : ¬ es.all RExp.isValue := by
    simp only [List.all_eq_true, not_forall]
    exact ⟨e, splitExprList_mem h, by have := splitExprList_stop h; simpa using this⟩
  rw [nextExp, ite_eq_right hall]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  rfl

theorem call_isNormalized {foo : String} {es : List RExp}
    (h : (RExp.call foo es).isNormalized)
    : ∀ e ∈ es, e.isNormalized := by
  simp only [RExp.isNormalized, decide_eq_true_eq] at *
  rw [RExp.normalize] at h
  simp only [List.attach_map_val (f := RExp.normalize), RExp.call.injEq, true_and] at h
  exact map_normalize_eq_self h

theorem tuple_isNormalized {es : List RExp} (h : (RExp.tuple es).isNormalized)
    : (∀ e ∈ es, e.isNormalized) ∧ ¬ es.all RExp.isValue := by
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

theorem arr_isNormalized {es : List RExp} (h : (RExp.arr es).isNormalized)
    : (∀ e ∈ es, e.isNormalized) ∧ ¬ es.all RExp.isValue := by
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
      exact Bool.eq_iff_iff.mpr
        (by simp [List.all_eq_true]; exact forall₂_congr fun e he => by rw [ih e he])
  | _ => rw [RExp.isAssignExp.eq_def, RExp.isAssignVal.eq_def]; rfl

/-- Place expressions (`isPlaceExp`) are exactly the places (`isPlace`). -/
theorem RExp.isPlaceExp_eq_isPlace (e : RExp) : e.isPlaceExp = e.isPlace := by
  cases e <;> rfl

/--
  For well-formed expressions, `nextExp` (with `stop = isValue`) selects a redex in one call:
  applying `nextExp` again to the selected expression selects it itself.
-/
theorem nextExp_idem (e : RExp) (stop : RExp → Bool) (hs : stop = RExp.isValue)
    (hwf : e.wf)
    : (nextExp (nextExp e stop).1 RExp.isValue).1 = (nextExp e stop).1 := by
  fun_induction nextExp e stop with
  | case33 _ _ hall _ _ hs' | case36 _ _ hall _ _ hs' | case44 _ _ _ hall _ _ hs' =>
    obtain ⟨_, _, _, h'⟩ := splitExprList_some hall
    simp [h'] at hs'
  | _ =>
    subst hs
    first
    | (simp_all; done)
    | (rw [nextExp]; simp_all)
    | (exfalso; simp_all [RExp.isAssignExp_eq_isAssignVal]; done)
    | (dsimp only; rw [nextExp])

/-- For well-formed expressions, `decompose` is just `nextExp` with `stop = isValue`. -/
theorem decompose_eq_nextExp (e : RExp) (hwf : e.wf)
    : decompose e = nextExp e RExp.isValue := by
  rcases hn : nextExp e RExp.isValue with ⟨r, he⟩
  by_cases hid : r = e
  · subst hid
    have := nextExp_self_hole r RExp.isValue (by simp [hn])
    simp only [hn] at this
    simp [decompose_self r he hn, this]
  · have hfix := nextExp_idem e RExp.isValue rfl hwf
    simp only [hn] at hfix
    rw [decompose_step e r he hn hid,
      decompose_self r (nextExp r RExp.isValue).2 (Prod.ext hfix rfl)]
    rfl

/-- For well-formed expressions, `eval` is the base step on the expression selected by `nextExp`. -/
theorem eval_eq_nextExp {used : Used} (σ : SymState) (e : RExp) (hwf : e.wf)
    : eval σ e used
      = replaceCont (evalBase σ (nextExp e RExp.isValue).1 used)
          (nextExp e RExp.isValue).2 := by
  rw [eval_decompose, decompose_eq_nextExp e hwf]

-- TODO: prove that one evaluation step preserves well-formedness: every continuation expression
-- in `eval σ e` (equivalently `evalOld σ e`) is `wf` whenever `e` is. Since expressions are
-- normalized between two steps, this lets `eval_equiv` be applied at every step.

/--
  `eval` and `evalOld` agree on well-formed, normalized expressions.
-/
theorem eval_equiv {used : Used} (σ : SymState) (e : RExp) (hEWF : e.wf)
    (hN : e.isNormalized)
    : evalOld σ e used = eval σ e used := by
  match e with
  | .v _ | .x _ | .panic | .loop _ _ | .cont _ =>
      unfold evalOld eval evalBase nextExp
      simp [*]
  | .not e1 =>
      by_cases hv : e1.isValue
      · obtain ⟨vl, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
        unfold evalOld eval evalBase nextExp
        cases vl with
        | b bv => cases bv <;> simp [RExp.isValue, RExp.asValue]
        | _ => simp [RExp.isValue, RExp.asValue]
      · have hN1 : e1.isNormalized := by simpa [RExp.normalize] using hN
        rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.not e1) RExp.isValue = (e', .not ∘ he) := by
          rw [nextExp]; simp_all
        rw [evalOld_not_of_not_isValue σ e1 hv, eval_equiv σ e1 (by simp_all) hN1,
          eval_hole σ _ _ _ h1, eval_hole σ e1 _ _ hn, replaceCont_comp]
  | .ret e1 =>
      by_cases hv : e1.isValue
      · obtain ⟨vl, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
        unfold evalOld eval evalBase nextExp
        simp [RExp.isValue, RExp.asValue]
      · have hN1 : e1.isNormalized := by simpa [RExp.normalize] using hN
        rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.ret e1) RExp.isValue = (e', .ret ∘ he) := by
          rw [nextExp]; simp_all
        rw [evalOld_ret_of_not_isValue σ e1 hv, eval_equiv σ e1 (by simp_all) hN1,
          eval_hole σ _ _ _ h1, eval_hole σ e1 _ _ hn, replaceCont_comp]
  | .tplField e1 n =>
      by_cases hv : e1.isValue
      · obtain ⟨vl, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
        unfold evalOld eval evalBase nextExp
        cases vl <;> simp
      · have hN1 : e1.isNormalized := by
          simpa [RExp.isNormalized, RExp.normalize] using hN
        rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.tplField e1 n) RExp.isValue = (e', (.tplField · n) ∘ he) := by
          rw [nextExp]; simp_all
        rw [evalOld_tplField_of_not_isValue σ e1 n hv, eval_equiv σ e1 (by simp_all) hN1,
          eval_hole σ _ _ _ h1, eval_hole σ e1 _ _ hn, replaceCont_comp]
  | .mtch e1 arms =>
      by_cases hv : e1.isValue
      · obtain ⟨vl, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
        unfold evalOld eval evalBase nextExp
        cases arms with
        | nil =>
            -- `eval` evaluates the value (no step), `evalBase` panics: both empty
            simp; rw [evalOld.eq_def]; simp only [replaceCont, Set.image_empty]; rfl
        | cons arm arms =>
            obtain ⟨pat, b⟩ := arm
            simp
            generalize patMatch pat σ vl = r
            cases r <;> rfl
      · have hN1 : e1.isNormalized := by
          simpa [RExp.isNormalized, RExp.normalize] using hN
        rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.mtch e1 arms) RExp.isValue = (e', (.mtch · arms) ∘ he) := by
          rw [nextExp]; simp_all
        rw [evalOld_mtch_of_not_isValue σ e1 arms hv, eval_equiv σ e1 (by simp_all) hN1,
          eval_hole σ _ _ _ h1, eval_hole σ e1 _ _ hn, replaceCont_comp]
  | .brk lbl e1 =>
      by_cases hv : e1.isValue
      · obtain ⟨vl, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
        -- `eval` evaluates the value (no step), `evalBase` has no case for `brk`: both are empty
        unfold evalOld eval evalBase nextExp
        simp [RExp.isValue, RExp.asValue]
        rw [evalOld.eq_def]; simp only [replaceCont, Set.image_empty]; rfl
      · have hN1 : e1.isNormalized := by
          simpa [RExp.isNormalized, RExp.normalize] using hN
        rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.brk lbl e1) RExp.isValue = (e', (.brk lbl ·) ∘ he) := by
          rw [nextExp]; simp_all
        rw [evalOld_brk_of_not_isValue σ lbl e1 hv, eval_equiv σ e1 (by simp_all) hN1,
          eval_hole σ _ _ _ h1, eval_hole σ e1 _ _ hn, replaceCont_comp]
  | .op e1 o e2 =>
      simp only [RExp.isNormalized, RExp.normalize, RExp.op.injEq, true_and,
        decide_eq_true_eq]
        at hN
      by_cases hv1 : e1.isValue
      · obtain ⟨vl1, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
        by_cases hv2 : e2.isValue
        · obtain ⟨vl2, rfl⟩ : ∃ vl, e2 = .v vl := by cases e2 <;> simp_all
          unfold evalOld eval evalBase nextExp
          cases o <;> cases vl1 <;> cases vl2 <;> simp
        · rcases hn : nextExp e2 RExp.isValue with ⟨e', he⟩
          have h1
              : nextExp (.op (.v vl1) o e2) RExp.isValue
                = (e', (.op (.v vl1) o ·) ∘ he) := by
            rw [nextExp]; simp_all
          rw [evalOld_op_of_not_isValue_right σ vl1 e2 o hv2,
            eval_equiv σ e2 (by simp_all) (by simpa using hN.2), eval_hole σ _ _ _ h1,
            eval_hole σ e2 _ _ hn, replaceCont_comp]
      · rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.op e1 o e2) RExp.isValue = (e', (.op · o e2) ∘ he) := by
          rw [nextExp]; simp_all
        rw [evalOld_op_of_not_isValue_left σ e1 e2 o hv1,
          eval_equiv σ e1 (by simp_all) (by simpa using hN.1), eval_hole σ _ _ _ h1,
          eval_hole σ e1 _ _ hn, replaceCont_comp]
  | .ife e1 e2 e3 =>
      simp only [RExp.isNormalized, RExp.normalize, RExp.ife.injEq, decide_eq_true_eq]
        at hN
      by_cases hv : e1.isValue
      · obtain ⟨vl, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
        unfold evalOld eval evalBase nextExp
        cases vl with
        | b bv => cases bv <;> simp
        | _ => simp
      · rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.ife e1 e2 e3) RExp.isValue = (e', (.ife · e2 e3) ∘ he) := by
          rw [nextExp]; simp_all
        rw [evalOld_ife_of_not_isValue σ e1 e2 e3 hv,
          eval_equiv σ e1 (by simp_all) (by simpa using hN.1), eval_hole σ _ _ _ h1,
          eval_hole σ e1 _ _ hn, replaceCont_comp]
  | .lframe lbl body e1 =>
      have hN1 : e1.isNormalized := by
        simp only [RExp.isNormalized, RExp.normalize, RExp.lframe.injEq, true_and,
          decide_eq_true_eq]
          at hN ⊢
        exact hN.2
      by_cases hv : e1.isValue
      · obtain ⟨vl, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
        unfold evalOld eval evalBase nextExp
        simp
      by_cases hb : (nextExp e1 RExp.isValue).1.isBreakValOrContinue
      · -- a `break` with a value or a `continue` in evaluation position is resolved by the loop frame
        rw [evalOld_lframe_of_jump σ lbl body e1 hv hb,
          eval_of_nextExp_self σ _ id (by rw [nextExp]; simp only [hv, hb]; simp)]
      · rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
        have h1
            : nextExp (.lframe lbl body e1) RExp.isValue
              = (e', (.lframe lbl body ·) ∘ he) := by
          rw [nextExp]; simp_all
        rw [evalOld_lframe_of_not_jump σ lbl body e1 hv hb,
          eval_equiv σ e1 (by simp_all) hN1, eval_hole σ _ _ _ h1, eval_hole σ e1 _ _ hn,
          replaceCont_comp]
  | .block [] e1 xs =>
      simp only [RExp.isNormalized, RExp.normalize, List.map_nil, RExp.block.injEq,
        true_and, decide_eq_true_eq]
        at hN
      by_cases hv : e1.isValue
      · obtain ⟨vl, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
        unfold evalOld eval evalBase nextExp
        simp
      by_cases hb : (nextExp e1 RExp.isValue).1.leavesBlock
      · rw [evalOld_block_of_leavesBlock σ [] e1 xs hb,
          eval_of_nextExp_self σ _ id (by rw [nextExp]; simp only [hv, hb]; simp)]
      · rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.block [] e1 xs) RExp.isValue = (e', (.block [] · xs) ∘ he) := by
          rw [nextExp]; simp_all
        rw [evalOld_block_nil_of_not_isValue σ e1 xs hv hb,
          eval_equiv σ e1 (by simp_all) (by simpa using hN), eval_hole σ _ _ _ h1,
          eval_hole σ e1 _ _ hn, replaceCont_comp]
  | .block (.decl x e0 :: s) e2 xs =>
      have hN0 : e0.isNormalized := by
        simp only [RExp.isNormalized, RExp.normalize, List.map_cons, RStmt.normalize,
          RExp.block.injEq, List.cons.injEq, RStmt.decl.injEq, true_and,
          decide_eq_true_eq]
          at hN ⊢
        exact hN.1.1
      by_cases hv : e0.isValue
      · obtain ⟨vl, rfl⟩ : ∃ vl, e0 = .v vl := by cases e0 <;> simp_all
        unfold evalOld eval evalBase nextExp
        simp
      by_cases hb : (nextExp e0 RExp.isValue).1.leavesBlock
      · rw [evalOld_block_of_leavesBlock σ (.decl x e0 :: s) e2 xs hb,
          eval_of_nextExp_self σ _ id (by rw [nextExp]; simp only [hv, hb]; simp)]
      · rcases hn : nextExp e0 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.block (.decl x e0 :: s) e2 xs) RExp.isValue
            = (e', fun y => .block (.decl x (he y) :: s) e2 xs) := by
          rw [nextExp]; simp_all
        rw [evalOld_block_decl_of_not_isValue σ x e0 s e2 xs hv hb,
          eval_equiv σ e0 (by simp_all) hN0, eval_hole σ _ _ _ h1, eval_hole σ e0 _ _ hn,
          replaceCont_comp]
        rfl
  | .block (.expr e0 :: s) e2 xs =>
      have hN0 : e0.isNormalized := by
        simp only [RExp.isNormalized, RExp.normalize, List.map_cons, RStmt.normalize,
          RExp.block.injEq, List.cons.injEq, RStmt.expr.injEq, decide_eq_true_eq]
          at hN ⊢
        exact hN.1.1
      by_cases hv : e0.isValue
      · obtain ⟨vl, rfl⟩ : ∃ vl, e0 = .v vl := by cases e0 <;> simp_all
        unfold evalOld eval evalBase nextExp
        simp
      by_cases hb : (nextExp e0 RExp.isValue).1.leavesBlock
      · rw [evalOld_block_of_leavesBlock σ (.expr e0 :: s) e2 xs hb,
          eval_of_nextExp_self σ _ id (by rw [nextExp]; simp only [hv, hb]; simp)]
      · rcases hn : nextExp e0 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.block (.expr e0 :: s) e2 xs) RExp.isValue
            = (e', fun y => .block (.expr (he y) :: s) e2 xs) := by
          rw [nextExp]; simp_all
        rw [evalOld_block_expr_of_not_isValue σ e0 s e2 xs hv hb,
          eval_equiv σ e0 (by simp_all) hN0, eval_hole σ _ _ _ h1, eval_hole σ e0 _ _ hn,
          replaceCont_comp]
        rfl
  | .tuple es =>
      obtain ⟨hNs, hall⟩ := tuple_isNormalized hN
      obtain ⟨pre, e1, post, hs⟩ := splitExprList_some hall
      have hmem : e1 ∈ es := splitExprList_mem hs
      rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
      have h1
          : nextExp (.tuple es) RExp.isValue
            = (e', fun x => .tuple (pre ++ [he x] ++ post)) := by
        rw [nextExp_tuple_split es pre post e1 _ hs, hn]
      rw [evalOld_tuple_split σ es pre post e1 hs,
        eval_equiv σ e1 (by simp_all) (hNs e1 hmem), eval_hole σ _ _ _ h1,
        eval_hole σ e1 _ _ hn, replaceCont_comp]
      rfl
  | .arr es =>
      obtain ⟨hNs, hall⟩ := arr_isNormalized hN
      obtain ⟨pre, e1, post, hs⟩ := splitExprList_some hall
      have hmem : e1 ∈ es := splitExprList_mem hs
      rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
      have h1
          : nextExp (.arr es) RExp.isValue
            = (e', fun x => .arr (pre ++ [he x] ++ post)) := by
        rw [nextExp_arr_split es pre post e1 _ hs, hn]
      rw [evalOld_arr_split σ es pre post e1 hs,
        eval_equiv σ e1 (by simp_all) (hNs e1 hmem), eval_hole σ _ _ _ h1,
        eval_hole σ e1 _ _ hn, replaceCont_comp]
      rfl
  | .call foo es =>
      have hNs := call_isNormalized hN
      by_cases hall : es.all RExp.isValue
      · rw [eval_of_nextExp_self σ _ id (by rw [nextExp]; simp [hall]), evalOld.eq_def,
          evalBase.eq_def]
        simp only
        split
        · -- `splitExprList` cannot find a non-value when all arguments are values
          rename_i h
          have h1 := List.all_eq_true.mp hall _ (splitExprList_mem h)
          have h2 := splitExprList_stop h
          rw [h1] at h2
          cases h2
        · rfl
      · obtain ⟨pre, e1, post, hs⟩ := splitExprList_some hall
        have hmem : e1 ∈ es := splitExprList_mem hs
        rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
        have h1
            : nextExp (.call foo es) RExp.isValue
              = (e', fun x => .call foo (pre ++ [he x] ++ post)) := by
          rw [nextExp_call_split foo es pre post e1 _ hs, hn]
        rw [evalOld_call_split σ foo es pre post e1 hs,
          eval_equiv σ e1 (by simp_all) (hNs e1 hmem), eval_hole σ _ _ _ h1,
          eval_hole σ e1 _ _ hn, replaceCont_comp]
        rfl
  | .refS e1 =>
      by_cases hp : e1.isPlace
      · obtain ⟨y, rfl⟩ : ∃ y, e1 = .x y := by cases e1 <;> simp_all [RExp.isPlace]
        unfold evalOld eval evalBase nextExp
        simp [RExp.isPlace]
      · -- `wf` only allows references to places
        exfalso; cases e1 <;> simp_all [RExp.isPlaceExp, RExp.isPlace]
  | .refM e1 =>
      by_cases hp : e1.isPlace
      · obtain ⟨y, rfl⟩ : ∃ y, e1 = .x y := by cases e1 <;> simp_all [RExp.isPlace]
        unfold evalOld eval evalBase nextExp
        simp [RExp.isPlace]
      · -- `wf` only allows references to places
        exfalso; cases e1 <;> simp_all [RExp.isPlaceExp, RExp.isPlace]
  | .assign ae e2 =>
      simp only [RExp.isNormalized, RExp.normalize, RExp.assign.injEq, decide_eq_true_eq]
        at hN
      by_cases hv : e2.isValue
      · obtain ⟨vl, rfl⟩ : ∃ vl, e2 = .v vl := by cases e2 <;> simp_all
        by_cases ha : ae.isAssignVal
        · cases ae with
          | x y =>
              unfold evalOld eval evalBase nextExp
              simp
          | tuple es | arr es =>
              -- destructuring assignment: both `eval` and `eval` panic
              rw [eval]
              split
              rename_i e' he h'
              rw [nextExp] at h'
              simp only [ha] at h'
              simp at h'
              obtain ⟨rfl, rfl⟩ := h'
              simp
              rw [evalOld.eq_def]
              simp [ha]
              rw [evalBase.eq_def]; rfl
          | _ => rw [RExp.isAssignVal.eq_def] at ha; simp [RExp.isPlace] at ha
        · -- `wf` only allows assignments to assignable expressions
          exfalso
          simp only [RExp.wf, decide_eq_true_eq, RExp.isAssignExp_eq_isAssignVal] at hEWF
          exact ha hEWF.1
      · rcases hn : nextExp e2 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.assign ae e2) RExp.isValue = (e', (.assign ae ·) ∘ he) := by
          rw [nextExp]; simp_all
        rw [evalOld_assign_of_not_isValue σ ae e2 hv,
          eval_equiv σ e2 (by simp_all) (by simpa using hN.2), eval_hole σ _ _ _ h1,
          eval_hole σ e2 _ _ hn, replaceCont_comp]
  | .index e1 e2 =>
      simp only [RExp.isNormalized, RExp.normalize, RExp.index.injEq, decide_eq_true_eq]
        at hN
      by_cases hv1 : e1.isValue
      · obtain ⟨vl1, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
        by_cases hv2 : e2.isValue
        · obtain ⟨vl2, rfl⟩ : ∃ vl, e2 = .v vl := by cases e2 <;> simp_all
          unfold evalOld eval evalBase nextExp
          cases vl1 <;> cases vl2 <;> simp
        · rcases hn : nextExp e2 RExp.isValue with ⟨e', he⟩
          have h1
              : nextExp (.index (.v vl1) e2) RExp.isValue
                = (e', (.index (.v vl1) ·) ∘ he) := by
            rw [nextExp]; simp_all
          rw [evalOld_index_of_not_isValue_right σ vl1 e2 hv2,
            eval_equiv σ e2 (by simp_all) (by simpa using hN.2), eval_hole σ _ _ _ h1,
            eval_hole σ e2 _ _ hn, replaceCont_comp]
      · rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
        have h1 : nextExp (.index e1 e2) RExp.isValue = (e', (.index · e2) ∘ he) := by
          rw [nextExp]; simp_all
        rw [evalOld_index_of_not_isValue_left σ e1 e2 hv1,
          eval_equiv σ e1 (by simp_all) (by simpa using hN.1), eval_hole σ _ _ _ h1,
          eval_hole σ e1 _ _ hn, replaceCont_comp]
  | .enumerate e1 n =>
      have hN1 : e1.isNormalized := by simpa [RExp.normalize] using hN
      by_cases hv : e1.isValue
      · obtain ⟨vl, rfl⟩ : ∃ vl, e1 = .v vl := by cases e1 <;> simp_all
        unfold evalOld eval evalBase nextExp
        simp
      · rcases hn : nextExp e1 RExp.isValue with ⟨e', he⟩
        have h1
            : nextExp (.enumerate e1 n) RExp.isValue = (e', (.enumerate · n) ∘ he) := by
          rw [nextExp]; simp_all
        rw [evalOld_enumerate_of_not_isValue σ e1 n hv, eval_equiv σ e1 (by simp_all) hN1,
          eval_hole σ _ _ _ h1, eval_hole σ e1 _ _ hn, replaceCont_comp]
  | .get i =>
      rw [eval_of_nextExp_self σ _ id (by rw [nextExp]), evalOld.eq_def, evalBase.eq_def]
termination_by e
