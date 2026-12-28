import RustLAGC.Eval.Alpha

/-!
  Related expressions take related steps: `eval_sim` lifts a comparison of all rules of `evalBase` to
  `eval`. Used for the proof of Lemma 3.23, (53).
-/

-- Some proofs handle several constructors at once, and not all of them need every tactic.
set_option linter.unusedTactic false

section
variable {V : Val → Val → Prop} {C : CId → CId → Prop} {R : LVar → LVar → Prop}

/-! ### Evaluation contexts -/

theorem Alpha.isValue_eq {e e'} (h : Alpha V C R (.e e) (.e e'))
    : e.isValue = e'.isValue := by
  cases h <;> simp

theorem Alpha.isPlace_eq {e e'} (h : Alpha V C R (.e e) (.e e'))
    : e.isPlace = e'.isPlace := by
  cases h <;> simp

theorem Alpha.all_eq {p : RExp → Bool} {es es'} (h : Alpha V C R (.es es) (.es es'))
    (hp : ∀ e e', e ∈ es → Alpha V C R (.e e) (.e e') → p e = p e')
    : es.all p = es'.all p := by
  induction es generalizing es' with
  | nil => cases h; rfl
  | cons e es ih =>
      cases h with
      | cons h1 h2 =>
          simp only [List.all_cons, hp _ _ (by simp) h1,
            ih h2 fun e e' he => hp e e' (by simp [he])]

theorem Alpha.isAssignVal_eq {e e'} (h : Alpha V C R (.e e) (.e e'))
    : e.isAssignVal = e'.isAssignVal := by
  induction e generalizing e' with
  | tuple es ih | arr es ih =>
      rcases h with _ | _
      all_goals
        rename_i h
        simpa using h.all_eq (p := RExp.isAssignVal) fun e e' he h => ih e he h
  | _ => cases h <;> simp

theorem Alpha.isBreakValOrContinue_eq {e e'} (h : Alpha V C R (.e e) (.e e'))
    : e.isBreakValOrContinue = e'.isBreakValOrContinue := by
  cases h
  case brk h => exact h.isValue_eq
  all_goals rfl

theorem Alpha.leavesBlock_eq {e e'} (h : Alpha V C R (.e e) (.e e'))
    : e.leavesBlock = e'.leavesBlock := by
  cases h
  case brk h | ret h => exact h.isValue_eq
  all_goals rfl

/-- The context of a redex: related subexpressions give related expressions. -/
def CtxRel (V : Val → Val → Prop) (C : CId → CId → Prop) (R : LVar → LVar → Prop)
    (e e' : RExp) (n n' : RExp × HoleExp)
    : Prop :=
  Alpha V C R (.e n.1) (.e n'.1)
  ∧ (n.1 = e ↔ n'.1 = e')
  ∧ ∀ m m', Alpha V C R (.e m) (.e m') → Alpha V C R (.e (n.2 m)) (.e (n'.2 m'))

theorem ctx_self {e e'} (h : Alpha V C R (.e e) (.e e'))
    : CtxRel V C R e e' (e, id) (e', id) :=
  ⟨h, by simp, fun _ _ h => h⟩

theorem ctx_sub {a a' e e' : RExp} {n n' : RExp × HoleExp} {f f' : RExp → RExp}
    (h : CtxRel V C R a a' n n') (hn : sizeOf n.1 < sizeOf e)
    (hn' : sizeOf n'.1 < sizeOf e')
    (hf : ∀ m m', Alpha V C R (.e m) (.e m') → Alpha V C R (.e (f m)) (.e (f' m')))
    : CtxRel V C R e e' (n.1, f ∘ n.2) (n'.1, f' ∘ n'.2) := by
  refine ⟨h.1, ?_, fun m m' hm => hf _ _ (h.2.2 m m' hm)⟩
  exact iff_of_false (fun h => by rw [h] at hn; omega) (fun h => by rw [h] at hn'; omega)

/-- `splitExprList` splits related lists at the same position. -/
theorem split_rel {p : RExp → Bool} (hp : ∀ e e', Alpha V C R (.e e) (.e e') → p e = p e')
    {es es' pre post : List RExp} {e : RExp} (h : Alpha V C R (.es es) (.es es'))
    (hs : splitExprList es p = (pre, some e, post))
    : ∃ pre' e' post',
        splitExprList es' p = (pre', some e', post')
        ∧ Alpha V C R (.e e) (.e e')
        ∧ ∀ m m',
            Alpha V C R (.e m) (.e m')
            → Alpha V C R (.es (pre ++ [m] ++ post)) (.es (pre' ++ [m'] ++ post')) := by
  induction es generalizing es' pre with
  | nil => simp [splitExprList] at hs
  | cons a es ih =>
      cases h with
      | cons h1 h2 =>
          rename_i a' es'
          rw [splitExprList] at hs ⊢
          rw [← hp _ _ h1]
          split at hs
          · rename_i hpa
            rcases hr : splitExprList es p with ⟨pre0, o, post0⟩
            rw [hr] at hs
            simp only [Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl, rfl⟩ := hs
            obtain ⟨pre', e', post', hr', he, hc⟩ := ih h2 hr
            exact ⟨a' :: pre', e', post', by simp [hpa, hr'], he, fun m m' hm => .cons h1 (hc m m' hm)⟩
          · rename_i hpa
            cases hs
            exact ⟨[], a', es', by simp [hpa], h1, fun m m' hm => .cons hm h2⟩

private theorem next_lt {a e : RExp} (stop) (h : sizeOf a < sizeOf e)
    : sizeOf (nextExp a stop).1 < sizeOf e :=
  Nat.lt_of_le_of_lt (nextExp_sizeOf a stop).1 h

/-- `nextExp` selects related subexpressions of related expressions. -/
theorem nextExp_rel {e e' : RExp} (h : Alpha V C R (.e e) (.e e')) (stop : RExp → Bool)
    (hs : ∀ e e', Alpha V C R (.e e) (.e e') → stop e = stop e')
    : CtxRel V C R e e' (nextExp e stop) (nextExp e' stop) := by
  have hv : ∀ e e', Alpha V C R (.e e) (.e e') → e.isValue = e'.isValue := fun _ _ h => h.isValue_eq
  have ih : ∀ {a a'}, sizeOf a < sizeOf e → Alpha V C R (.e a) (.e a') → ∀ stop,
      (∀ e e', Alpha V C R (.e e) (.e e') → stop e = stop e')
      → CtxRel V C R a a' (nextExp a stop) (nextExp a' stop) :=
    fun _ h stop hs => nextExp_rel h stop hs
  have self : (nextExp e stop) = (e, id) → (nextExp e' stop) = (e', id)
      → CtxRel V C R e e' (nextExp e stop) (nextExp e' stop) := by
    intro h1 h2; rw [h1, h2]; exact ctx_self h
  cases h with
  | v | x | get | panic | cont | loop => exact self (by rw [nextExp]) (by rw [nextExp])
  | not h1 | ret h1 | brk h1 | enumerate h1 | tplField h1 =>
      rw [nextExp, nextExp, hv _ _ h1]
      split
      · exact ctx_self (by constructor; exact h1)
      · exact ctx_sub (ih (by simp; try omega) h1 _ hv) (next_lt _ (by simp; try omega))
          (next_lt _ (by simp; try omega)) (fun _ _ hm => by constructor; exact hm)
  | refS h1 | refM h1 =>
      rw [nextExp, nextExp, h1.isPlace_eq]
      split
      · exact ctx_self (by constructor; exact h1)
      · exact ctx_sub (ih (by simp) h1 _ fun _ _ h => h.isPlace_eq) (next_lt _ (by simp))
          (next_lt _ (by simp)) (fun _ _ hm => by constructor; exact hm)
  | @block _ xs xs' _ _ hx h1 =>
      rw [nextExp, nextExp, hv _ _ h1]
      split
      · exact ctx_self (.block hx h1)
      have hn := ih (by simp; omega) h1 RExp.isValue hv
      simp only [hn.1.leavesBlock_eq]
      split
      · exact ctx_self (.block hx h1)
      · exact ctx_sub hn (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega))
          (f := (.block [] · xs)) (f' := (.block [] · xs')) (fun _ _ hm => .block hx hm)
  | @expr _ xs xs' e1 e1' s e s' e' hx h1 h2 =>
      rw [nextExp, nextExp, hv _ _ h1]
      split
      · exact ctx_self (.expr hx h1 h2)
      have hn := ih (by simp; omega) h1 RExp.isValue hv
      simp only [hn.1.leavesBlock_eq]
      split
      · exact ctx_self (.expr hx h1 h2)
      · exact ctx_sub hn (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega))
          (f := fun y => .block (.expr y :: s) e xs)
          (f' := fun y => .block (.expr y :: s') e' xs')
          (fun _ _ hm => .expr hx hm h2)
  | @decl _ xs xs' e1 e1' x y s e s' e' hx h1 h2 =>
      rw [nextExp, nextExp, hv _ _ h1]
      split
      · exact ctx_self (.decl hx h1 h2)
      have hn := ih (by simp; omega) h1 RExp.isValue hv
      simp only [hn.1.leavesBlock_eq]
      split
      · exact ctx_self (.decl hx h1 h2)
      · exact ctx_sub hn (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega))
          (f := fun z => .block (.decl x z :: s) e xs)
          (f' := fun z => .block (.decl y z :: s') e' xs')
          (fun _ _ hm => .decl hx hm h2)
  | ife h1 h2 h3 =>
      rw [nextExp, nextExp, hv _ _ h1]
      split
      · exact ctx_self (.ife h1 h2 h3)
      · exact ctx_sub (ih (by simp; omega) h1 _ hv) (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega))
          (fun _ _ hm => .ife hm h2 h3)
  | mtch h1 h2 =>
      rw [nextExp, nextExp, hv _ _ h1]
      split
      · exact ctx_self (.mtch h1 h2)
      · exact ctx_sub (ih (by simp; omega) h1 _ hv) (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega))
          (fun _ _ hm => .mtch hm h2)
  | op h1 h2 =>
      rw [nextExp, nextExp, hv _ _ h1, hv _ _ h2]
      split
      · exact ctx_self (.op h1 h2)
      split
      · exact ctx_sub (ih (by simp; omega) h1 _ hv) (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega))
          (fun _ _ hm => .op hm h2)
      · exact ctx_sub (ih (by simp; omega) h2 _ hv) (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega))
          (fun _ _ hm => .op h1 hm)
  | index h1 h2 =>
      rw [nextExp, nextExp, hs _ _ h1, hv _ _ h2]
      split
      · exact ctx_self (.index h1 h2)
      split
      · exact ctx_sub (ih (by simp; omega) h1 _ hs) (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega))
          (fun _ _ hm => .index hm h2)
      · exact ctx_sub (ih (by simp; omega) h2 _ hv) (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega))
          (fun _ _ hm => .index h1 hm)
  | assign h1 h2 =>
      rw [nextExp, nextExp, h1.isAssignVal_eq, hv _ _ h2]
      split
      · exact ctx_self (.assign h1 h2)
      split
      · exact ctx_sub (ih (by simp; omega) h2 _ hv) (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega))
          (fun _ _ hm => .assign h1 hm)
      · exact ctx_sub (ih (by simp; omega) h1 _ fun _ _ h => h.isAssignVal_eq)
          (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega)) (fun _ _ hm => .assign hm h2)
  | lframe h1 h2 =>
      have hn := ih (by simp; omega) h2 RExp.isValue hv
      have hb := hn.1.isBreakValOrContinue_eq
      rw [nextExp, nextExp, hv _ _ h2]
      split
      · exact ctx_self (.lframe h1 h2)
      simp only [hb]
      split
      · exact ctx_self (.lframe h1 h2)
      · exact ctx_sub hn (next_lt _ (by simp; omega)) (next_lt _ (by simp; omega))
          (fun _ _ hm => .lframe h1 hm)
  | @arr _ es es' h1 =>
      by_cases hall : es.all stop
      · exact self (by rw [nextExp, ite_eq_left hall])
          (by rw [nextExp, ite_eq_left (h1.all_eq (fun _ _ _ => hs _ _) ▸ hall)])
      · obtain ⟨pre, a, post, hsp⟩ := splitExprList_some hall
        obtain ⟨pre', a', post', hsp', ha, hc⟩ := split_rel hs h1 hsp
        rw [nextExp_arr_split _ _ _ _ _ hsp, nextExp_arr_split _ _ _ _ _ hsp']
        have hm := List.sizeOf_lt_of_mem (splitExprList_mem hsp)
        have hm' := List.sizeOf_lt_of_mem (splitExprList_mem hsp')
        exact ctx_sub (ih (by simp; omega) ha _ hs) (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega))
          (f := fun x => .arr (pre ++ [x] ++ post)) (f' := fun x => .arr (pre' ++ [x] ++ post'))
          (fun _ _ hm => .arr (hc _ _ hm))
  | @tuple _ es es' h1 =>
      by_cases hall : es.all stop
      · exact self (by rw [nextExp, ite_eq_left hall])
          (by rw [nextExp, ite_eq_left (h1.all_eq (fun _ _ _ => hs _ _) ▸ hall)])
      · obtain ⟨pre, a, post, hsp⟩ := splitExprList_some hall
        obtain ⟨pre', a', post', hsp', ha, hc⟩ := split_rel hs h1 hsp
        rw [nextExp_tuple_split _ _ _ _ _ hsp, nextExp_tuple_split _ _ _ _ _ hsp']
        have hm := List.sizeOf_lt_of_mem (splitExprList_mem hsp)
        have hm' := List.sizeOf_lt_of_mem (splitExprList_mem hsp')
        exact ctx_sub (ih (by simp; omega) ha _ hs) (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega))
          (f := fun x => .tuple (pre ++ [x] ++ post)) (f' := fun x => .tuple (pre' ++ [x] ++ post'))
          (fun _ _ hm => .tuple (hc _ _ hm))
  | @call _ es es' foo h1 =>
      by_cases hall : es.all RExp.isValue
      · exact self (by rw [nextExp, ite_eq_left hall])
          (by rw [nextExp, ite_eq_left (h1.all_eq (fun _ _ _ => hv _ _) ▸ hall)])
      · obtain ⟨pre, a, post, hsp⟩ := splitExprList_some hall
        obtain ⟨pre', a', post', hsp', ha, hc⟩ := split_rel hv h1 hsp
        rw [nextExp_call_split _ _ _ _ _ _ hsp, nextExp_call_split _ _ _ _ _ _ hsp']
        have hm := List.sizeOf_lt_of_mem (splitExprList_mem hsp)
        have hm' := List.sizeOf_lt_of_mem (splitExprList_mem hsp')
        exact ctx_sub (ih (by simp; omega) ha _ hv) (next_lt _ (by simp; omega))
          (next_lt _ (by simp; omega))
          (f := fun x => .call foo (pre ++ [x] ++ post))
          (f' := fun x => .call foo (pre' ++ [x] ++ post'))
          (fun _ _ hm => .call (hc _ _ hm))
termination_by sizeOf e

/-- `decompose` splits related expressions into related redexes and contexts. -/
theorem decompose_rel {e e' : RExp} (h : Alpha V C R (.e e) (.e e'))
    : Alpha V C R (.e (decompose e).1) (.e (decompose e').1)
      ∧ ∀ m m',
          Alpha V C R (.e m) (.e m')
          → Alpha V C R (.e ((decompose e).2 m)) (.e ((decompose e').2 m')) := by
  have hn := nextExp_rel h RExp.isValue fun _ _ h => h.isValue_eq
  by_cases hid : (nextExp e RExp.isValue).1 = e
  · rw [decompose_self e (nextExp e RExp.isValue).2 (Prod.ext hid rfl),
      decompose_self e' (nextExp e' RExp.isValue).2 (Prod.ext (hn.2.1.mp hid) rfl)]
    exact ⟨h, fun _ _ hm => hm⟩
  · have hlt := (nextExp_sizeOf e RExp.isValue).2.resolve_left hid
    rw [decompose_step e _ _ rfl hid,
      decompose_step e' _ _ rfl fun h => hid (hn.2.1.mpr h)]
    have ih := decompose_rel hn.1
    exact ⟨ih.1, fun _ _ hm => hn.2.2 _ _ (ih.2 _ _ hm)⟩
termination_by sizeOf e

/-! ### Renaming both sides -/

/-- Declaring a variable with different fresh names on both sides. -/
theorem Alpha.rename_both {x y X Y : LVar} {a a' : RExp}
    (h : Alpha V C (upd R x y) (.e a) (.e a')) (hX : ∀ v, ¬ R X v) (hY : ∀ u, ¬ R u Y)
    (hXd : X ∉ a.declVars) (hYd : Y ∉ a'.declVars)
    : Alpha V C (upd R X Y) (.e (a.rename x X)) (.e (a'.rename y Y)) := by
  have h1 := h.rename_left x X (S := fun w v => ∃ u, upd R x y u v ∧ w = if u = x then X else u)
    (fun u v huv => ⟨u, huv, rfl⟩) (by unfold upd; grind) hXd
  have h2 := h1.symm.rename_left y Y (S := flip (upd R X Y))
    (by unfold upd flip; grind) (by unfold upd flip; grind) hYd
  exact h2.symm

theorem Alpha.renameAll_both {l l' : List (LVar × LVar)} {a a' : RExp}
    {S : LVar → LVar → Prop} (h : Alpha V C R (.e a) (.e a'))
    (hS : ∀ u v, R u v → S (renVar l u) (renVar l' v))
    (hl : ∀ X ∈ l.map Prod.snd, (∀ u v, R u v → u ≠ X) ∧ X ∉ a.declVars)
    (hl' : ∀ X ∈ l'.map Prod.snd, (∀ u v, R u v → v ≠ X) ∧ X ∉ a'.declVars)
    (hn : (l.map Prod.snd).Nodup) (hn' : (l'.map Prod.snd).Nodup)
    : Alpha V C S (.e (a.renameAll l)) (.e (a'.renameAll l')) := by
  have h1 := h.renameAll_left l (S := fun w v => ∃ u, R u v ∧ w = renVar l u)
    (fun u v huv => ⟨u, huv, rfl⟩) hl hn
  have h2 := h1.symm.renameAll_left l' (S := flip S)
    (by rintro v _ ⟨u, huv, rfl⟩; exact hS u v huv)
    (fun X hX => ⟨by rintro v _ ⟨u, huv, rfl⟩; exact (hl' X hX).1 u v huv, (hl' X hX).2⟩) hn'
  exact h2.symm

end

/-! ### States -/

@[simp]
def SValRel (A : LVar → LVar → Prop) (B : BId → BId → Prop) : SVal → SVal → Prop
  | .sym, .sym => True
  | .val v, .val w => ValRel A B v w
  | _, _ => False

/--
  Two states are equal up to names. `A` relates all variables of both. It also relates the variables that
  rule (40) has dropped, since references can still mention them; they are in neither of the states.
-/
structure StRel (A : LVar → LVar → Prop) (B : BId → BId → Prop) (σ σ' : SymState)
    : Prop where
  find
    : ∀ u v,
        A u v
        → (σ.find? u = none ∧ σ'.find? v = none)
          ∨ ∃ s s', σ.find? u = some s ∧ σ'.find? v = some s' ∧ SValRel A B s s'
  left : ∀ u ∈ σ.dom, ∃ v, A u v
  right : ∀ v ∈ σ'.dom, ∃ u, A u v

theorem SymState.mem_dom {σ : SymState} {x : LVar}
    : x ∈ σ.dom ↔ ∃ s, σ.find? x = some s := by
  simp [SymState.find_noDups, -SymState.find?]

theorem SymState.find?_insert (σ : SymState) (x y : LVar) (s : SVal)
    : (σ.insert x s).find? y = if y = x then some s else σ.find? y := by
  have key
      : ∀ l : AssocList LVar SVal,
          (l.insert x s).find? y = if y = x then some s else l.find? y := by
    intro l
    simp only [AssocList.insert]
    split
    · rename_i hc
      induction l with
      | nil => simp [AssocList.contains, AssocList.any] at hc
      | cons k v t ih =>
          simp only [AssocList.contains, AssocList.any, Bool.or_eq_true, beq_iff_eq]
            at hc ih
          by_cases hk : k = x
          · subst hk; simp only [AssocList.replace, BEq.rfl, AssocList.find?]; grind
          · have : (k == x) = false := by simpa using hk
            simp only [AssocList.replace, this, AssocList.find?, ih (hc.resolve_left hk)]
            grind
    · simp only [AssocList.find?]; grind
  exact key σ.list

theorem SymState.dom_insert {σ : SymState} {x y : LVar} {s : SVal}
    : y ∈ (σ.insert x s).dom ↔ y = x ∨ y ∈ σ.dom := by
  simp only [SymState.mem_dom, SymState.find?_insert]
  split <;> simp_all

theorem SValRel.mono {A A' : LVar → LVar → Prop} {B B' : BId → BId → Prop} {s s' : SVal}
    (hA : ∀ x y, A x y → A' x y) (h : SValRel A B s s')
    (hB : ∀ b c, B b c → s.containsBId b → s'.containsBId c → B' b c)
    : SValRel A' B' s s' := by
  cases s <;> cases s' <;> simp_all
  exact ValRel.mono hA h hB

theorem SValRel.symm {A : LVar → LVar → Prop} {B : BId → BId → Prop} {s s' : SVal}
    (h : SValRel A B s s')
    : SValRel (flip A) (flip B) s' s := by
  cases s <;> cases s' <;> simp_all
  exact h.symm

section
variable {A A' : LVar → LVar → Prop} {B B' : BId → BId → Prop} {σ σ' : SymState}

theorem StRel.symm (h : StRel A B σ σ') : StRel (flip A) (flip B) σ' σ where
  find u v huv := by
    rcases h.find v u huv with ⟨h1, h2⟩ | ⟨s, s', h1, h2, h3⟩
    · exact .inl ⟨h2, h1⟩
    · exact .inr ⟨s', s, h2, h1, h3.symm⟩
  left := h.right
  right := h.left

theorem StRel.mem_iff (h : StRel A B σ σ') {u v} (huv : A u v)
    : u ∈ σ.dom ↔ v ∈ σ'.dom := by
  rw [SymState.mem_dom, SymState.mem_dom]
  rcases h.find u v huv with ⟨h1, h2⟩ | ⟨s, s', h1, h2, _⟩ <;> simp [h1, h2, -SymState.find?]

theorem SymState.containsBId_of_find {σ : SymState} {x s b} (h : σ.find? x = some s)
    (hb : s.containsBId b)
    : σ.containsBId b := by
  have := (SymState.find_noDups σ x s).mp h
  simp only [SymState.containsBId, SymState.range, List.any_map, List.any_eq_true]
  exact ⟨_, this, hb⟩

theorem StRel.mono (h : StRel A B σ σ')
    (hB : ∀ b c, B b c → σ.containsBId b → σ'.containsBId c → B' b c)
    : StRel A B' σ σ' where
  find u v huv := by
    refine (h.find u v huv).imp id fun ⟨s, s', h1, h2, h3⟩ => ?_
    exact ⟨s, s', h1, h2, h3.mono (fun _ _ h => h) fun b c hbc hb hc =>
      hB b c hbc (SymState.containsBId_of_find h1 hb) (SymState.containsBId_of_find h2 hc)⟩
  left := h.left
  right := h.right

theorem upd_of_fresh {R : α → β → Prop} {x y} (hx : ∀ v, ¬ R x v) (hy : ∀ u, ¬ R u y)
    : ∀ u v, R u v → upd R x y u v :=
  fun u v h => .inr ⟨fun e => hx v (e ▸ h), fun e => hy u (e ▸ h), h⟩

theorem StRel.insert_fresh (h : StRel A B σ σ') {X Y s s'} (hX : ∀ v, ¬ A X v)
    (hY : ∀ u, ¬ A u Y) (hs : SValRel A B s s')
    : StRel (upd A X Y) B (σ.insert X s) (σ'.insert Y s') := by
  have hup := upd_of_fresh (R := A) hX hY
  refine ⟨?_, ?_, ?_⟩
  · rintro u v (⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩)
    · exact .inr ⟨s, s', by simp [SymState.find?_insert, -SymState.find?, -SymState.insert],
        by simp [SymState.find?_insert, -SymState.find?, -SymState.insert],
        hs.mono hup fun _ _ h _ _ => h⟩
    · rw [SymState.find?_insert, SymState.find?_insert, ite_eq_right h1, ite_eq_right h2]
      refine (h.find u v h3).imp id fun ⟨t, t', h4, h5, h6⟩ => ?_
      exact ⟨t, t', h4, h5, h6.mono hup fun _ _ h _ _ => h⟩
  · intro u hu
    rcases SymState.dom_insert.mp hu with rfl | hu
    · exact ⟨Y, .inl ⟨rfl, rfl⟩⟩
    · exact (h.left u hu).imp fun v => hup u v
  · intro v hv
    rcases SymState.dom_insert.mp hv with rfl | hv
    · exact ⟨X, .inl ⟨rfl, rfl⟩⟩
    · exact (h.right v hv).imp fun u => hup u v

theorem StRel.insert (h : StRel A B σ σ') (hA : Inj A) {x y s s'} (hxy : A x y)
    (hs : SValRel A B s s')
    : StRel A B (σ.insert x s) (σ'.insert y s') := by
  refine ⟨fun u v huv => ?_, fun u hu => ?_, fun v hv => ?_⟩
  · simp only [SymState.find?_insert]
    by_cases hu : u = x
    · subst hu
      obtain rfl := hA.1 _ _ _ hxy huv
      exact .inr ⟨s, s', by simp, by simp, hs⟩
    · have hv : v ≠ y := fun e => hu (hA.2 _ _ _ huv (e ▸ hxy))
      simpa [hu, hv, -SymState.find?] using h.find u v huv
  · rcases SymState.dom_insert.mp hu with rfl | hu
    · exact ⟨y, hxy⟩
    · exact h.left u hu
  · rcases SymState.dom_insert.mp hv with rfl | hv
    · exact ⟨x, hxy⟩
    · exact h.right v hv

theorem SymState.find?_removeAll (σ : SymState) (xs : List LVar) (x : LVar)
    : (σ.removeAll xs).find? x = if x ∈ xs then none else σ.find? x := by
  have key : ∀ s, (σ.removeAll xs).find? x = some s ↔ σ.find? x = some s ∧ x ∉ xs := by
    intro s
    rw [SymState.find_noDups, SymState.find_noDups]
    simp [SymState.removeAll, SymState.toList]
  split
  · refine Option.eq_none_iff_forall_ne_some.mpr fun s hs => ?_
    exact ((key s).mp hs).2 ‹_›
  · refine Option.ext fun s => ?_
    rw [key s]
    exact and_iff_left ‹_›

/-- Rule (40): the relation of the names stays, since references can still mention the variables. -/
theorem StRel.removeAll (h : StRel A B σ σ') (hA : Inj A) {xs xs'}
    (hx : List.Forall₂ A xs xs')
    : StRel A B (σ.removeAll xs) (σ'.removeAll xs') := by
  have mem : ∀ u v, A u v → (u ∈ xs ↔ v ∈ xs') := by
    intro u v huv
    induction hx with
    | nil => simp
    | cons h1 _ ih =>
        rw [List.mem_cons, List.mem_cons, ih]
        refine or_congr_left ⟨?_, ?_⟩
        · rintro rfl; exact hA.1 _ _ _ huv h1
        · rintro rfl; exact hA.2 _ _ _ huv h1
  have dom : ∀ (σ : SymState) xs u, u ∈ (σ.removeAll xs).dom → u ∈ σ.dom := by
    intro σ xs u hu
    rw [SymState.mem_dom, SymState.find?_removeAll] at hu
    obtain ⟨s, hu⟩ := hu
    split at hu
    · cases hu
    · exact SymState.mem_dom.mpr ⟨s, hu⟩
  refine ⟨
    fun u v huv => ?_,
    fun u hu => h.left u (dom _ _ _ hu),
    fun v hv => h.right v (dom _ _ _ hv)
  ⟩
  rw [SymState.find?_removeAll, SymState.find?_removeAll]
  by_cases hu : u ∈ xs
  · exact .inl ⟨ite_eq_left hu, ite_eq_left ((mem u v huv).mp hu)⟩
  · rw [ite_eq_right hu, ite_eq_right (hu ∘ (mem u v huv).mpr)]
    exact h.find u v huv

end
