import RustLAGC.Eval.AlphaStep

/-!
  The scopes of the open blocks in an expression, for the proof of Lemma 3.23, (56): the state holds
  exactly the variables in these scopes, apart from the ones that were there at the start.

  This file defines the scopes (`Live`) and relates those of an expression to those of its redex
  (`Live.decompose`). `ScopesRules.lean` contains the local rules.
-/

/-- Adds the scope `xs` of a block to the scopes `Y` in the block; empty scopes are left out. -/
def addScope (xs : List LVar) (Y : List (List LVar)) : List (List LVar) :=
  if xs = [] then Y else xs :: Y

theorem addScope_append (xs Y Z) : addScope xs (Y ++ Z) = addScope xs Y ++ Z := by
  unfold addScope; split <;> rfl

theorem mem_addScope {xs Y} {x : LVar}
    : (∃ g ∈ addScope xs Y, x ∈ g) ↔ x ∈ xs ∨ ∃ g ∈ Y, x ∈ g := by
  unfold addScope; split <;> simp_all

@[simp] theorem addScope_nil (Y) : addScope [] Y = Y := rfl

/--
  The expression has not been evaluated yet: its blocks have no scopes, it contains neither `?i` nor
  values in patterns that are references, and its variables are in `D`. Its values are arbitrary.
-/
def Plain (D : List LVar) (e : RExp) : Prop :=
  ∃ e₀ : RExp,
    e₀.isSource
    ∧ Alpha (fun _ _ => True) (fun _ _ => True) (fun u _ => u ∈ D) (.e e) (.e e₀)

/--
  `Live p D e Y`: `e` occurs during the evaluation with the variables `D` in scope, and `Y` are the scopes
  of its open blocks, from the outside to the inside. A block is open if evaluation has started in it, so
  only the part of `e` that is evaluated next has open blocks. `p` is the condition at which `nextExp`
  stops. If a list or an index has an open block, then the expressions before it have already been
  evaluated and normalized.
-/
inductive Live : (RExp → Bool) → List LVar → Syn → List (List LVar) → Prop where
  | v : Live p D (.e (.v v)) []
  | x (h : x ∈ D) : Live p D (.e (.x x)) []
  | get : Live p D (.e (.get i)) []
  | panic : Live p D (.e .panic) []
  | cont : Live p D (.e (.cont l)) []
  | not (h : Live RExp.isValue D (.e a) Y) : Live p D (.e (.not a)) Y
  | ret (h : Live RExp.isValue D (.e a) Y) : Live p D (.e (.ret a)) Y
  | brk (h : Live RExp.isValue D (.e a) Y) : Live p D (.e (.brk l a)) Y
  | enumerate (h : Live RExp.isValue D (.e a) Y) : Live p D (.e (.enumerate a n)) Y
  | tplField (h : Live RExp.isValue D (.e a) Y) : Live p D (.e (.tplField a n)) Y
  | refS (h : Live RExp.isPlace D (.e a) Y) : Live p D (.e (.refS a)) Y
  | refM (h : Live RExp.isPlace D (.e a) Y) : Live p D (.e (.refM a)) Y
  | loop (h : Plain D b) : Live p D (.e (.loop l b)) []
  | lframe (h1 : Plain D b) (h2 : Live RExp.isValue D (.e a) Y)
    : Live p D (.e (.lframe l b a)) Y
  | ife (h1 : Live RExp.isValue D (.e a) Y) (h2 : Plain D b) (h3 : Plain D c)
    : Live p D (.e (.ife a b c)) Y
  | mtch (h1 : Live RExp.isValue D (.e a) Y) (h2 : Plain D (.mtch .panic as))
    : Live p D (.e (.mtch a as)) Y
  | op (h1 : Live RExp.isValue D (.e a) Y1) (h2 : Live RExp.isValue D (.e b) Y2)
    (h : Y2 = [] ∨ a.isValue)
    : Live p D (.e (.op a o b)) (Y1 ++ Y2)
  | index (h1 : Live p D (.e a) Y1) (h2 : Live RExp.isValue D (.e b) Y2)
    (h : Y2 = [] ∨ p a ∧ a.normalize = a)
    : Live p D (.e (.index a b)) (Y1 ++ Y2)
  | assign (h1 : Live RExp.isAssignVal D (.e a) Y1) (h2 : Live RExp.isValue D (.e b) Y2)
    (h : Y1 = [] ∨ b.isValue)
    : Live p D (.e (.assign a b)) (Y2 ++ Y1)
  | arr (h : Live p D (.es es) Y) : Live p D (.e (.arr es)) Y
  | tuple (h : Live p D (.es es) Y) : Live p D (.e (.tuple es)) Y
  | call (h : Live RExp.isValue D (.es es) Y) : Live p D (.e (.call f es)) Y
  | block (h : Live RExp.isValue (xs ++ D) (.e a) Y)
    : Live p D (.e (.block [] a xs)) (addScope xs Y)
  | expr (h1 : Live RExp.isValue (xs ++ D) (.e a) Y) (h2 : Plain (xs ++ D) (.block s e))
    : Live p D (.e (.block (.expr a :: s) e xs)) (addScope xs Y)
  | decl (h1 : Live RExp.isValue (xs ++ D) (.e a) Y)
    (h2 : Plain (x :: (xs ++ D)) (.block s e))
    : Live p D (.e (.block (.decl x a :: s) e xs)) (addScope xs Y)
  | nil : Live p D (.es []) []
  | cons (h1 : Live p D (.e a) Y1) (h2 : Live p D (.es as) Y2)
    (h : Y2 = [] ∨ p a ∧ a.normalize = a)
    : Live p D (.es (a :: as)) (Y1 ++ Y2)

/-! ### Expressions that have not been evaluated yet -/

theorem Plain.mono {D D' : List LVar} {e : RExp} (h : Plain D e) (hD : ∀ x ∈ D, x ∈ D')
    : Plain D' e := by
  obtain ⟨e₀, h1, h2⟩ := h
  exact ⟨e₀, h1, h2.mono (fun u _ => hD u) (fun _ _ h => h) fun _ _ h _ _ => h⟩

theorem Plain.of_source {e : RExp} {D : List LVar} (h : e.varsBound D) (hs : e.isSource)
    : Plain D e := by
  refine ⟨e, hs, ?_⟩
  have := Alpha.of_source (V := fun _ _ => True) (C := fun _ _ => True)
    (fun _ _ => trivial) e D h hs (fun u v => u = v ∧ u ∈ D) fun x hx => ⟨rfl, hx⟩
  exact this.mono (fun _ _ h => h.2) (fun _ _ h => h) fun _ _ h _ _ => h

/-- An expression that has not been evaluated yet has no open blocks. -/
theorem Alpha.live {V : Val → Val → Prop} {C : CId → CId → Prop} {R s t}
    (h : Alpha V C R s t)
    : ∀ (D : List LVar),
        (∀ u v, R u v → u ∈ D)
        → match s, t with
          | .e a, .e a₀ => a₀.isSource → ∀ p, Live p D (.e a) []
          | .es l, .es l₀ => (∀ a ∈ l₀, a.isSource) → ∀ p, Live p D (.es l) []
          | _, _ => True := by
  have pl : ∀ {R a a₀} {D : List LVar}, Alpha V C R (.e a) (.e a₀) → (∀ u v, R u v → u ∈ D)
      → a₀.isSource → Plain D a := fun h hR hs =>
    ⟨_, hs, h.mono hR (fun _ _ _ => trivial) fun _ _ _ _ _ => trivial⟩
  induction h with
  | v => exact fun _ _ _ _ => .v
  | x h => exact fun _ hR _ _ => .x (hR _ _ h)
  | get => exact fun _ _ hs _ => by simp [RExp.isSource] at hs
  | panic => exact fun _ _ _ _ => .panic
  | cont => exact fun _ _ _ _ => .cont
  | nil => exact fun _ _ _ _ => .nil
  | noArms | arm => intros; trivial
  | not _ ih | ret _ ih | brk _ ih | enumerate _ ih | tplField _ ih | refS _ ih
  | refM _ ih =>
      intro D hR hs p
      rw [RExp.isSource] at hs
      constructor; exact ih D hR hs _
  | loop h _ =>
      intro D hR hs p
      rw [RExp.isSource] at hs
      exact .loop (pl h hR hs)
  | lframe h1 _ _ ih =>
      intro D hR hs p
      rw [RExp.isSource, Bool.and_eq_true] at hs
      exact .lframe (pl h1 hR hs.1) (ih D hR hs.2 _)
  | ife _ h2 h3 ih =>
      intro D hR hs p
      rw [RExp.isSource, Bool.and_eq_true, Bool.and_eq_true] at hs
      exact .ife (ih D hR hs.1.1 _) (pl h2 hR hs.1.2) (pl h3 hR hs.2)
  | op _ _ ih1 ih2 =>
      intro D hR hs p
      rw [RExp.isSource, Bool.and_eq_true] at hs
      exact .op (ih1 D hR hs.1 _) (ih2 D hR hs.2 _) (.inl rfl)
  | index _ _ ih1 ih2 =>
      intro D hR hs p
      rw [RExp.isSource, Bool.and_eq_true] at hs
      exact .index (ih1 D hR hs.1 _) (ih2 D hR hs.2 _) (.inl rfl)
  | assign _ _ ih1 ih2 =>
      intro D hR hs p
      rw [RExp.isSource, Bool.and_eq_true] at hs
      exact .assign (ih1 D hR hs.1 _) (ih2 D hR hs.2 _) (.inl rfl)
  | arr _ ih | tuple _ ih | call _ ih =>
      intro D hR hs p
      rw [RExp.isSource] at hs
      constructor
      exact ih D hR (by simpa using hs) _
  | cons _ _ ih1 ih2 =>
      intro D hR hs p
      exact .cons (ih1 D hR (hs _ (by simp)) _)
        (ih2 D hR (fun a ha => hs a (by simp [ha])) _) (.inl rfl)
  | mtch _ h2 ih =>
      intro D hR hs p
      rw [RExp.isSource, Bool.and_eq_true] at hs
      refine .mtch (ih D hR hs.1 _) (pl (.mtch .panic h2) hR ?_)
      rw [RExp.isSource, Bool.and_eq_true]
      exact ⟨by simp [RExp.isSource], hs.2⟩
  | block hx _ ih =>
      intro D hR hs p
      rw [RExp.isSource, Bool.and_eq_true] at hs
      obtain rfl := List.isEmpty_iff.mp hs.1
      cases hx
      exact .block (xs := []) (ih D hR hs.2 _)
  | expr hx _ h2 ih =>
      intro D hR hs p
      rw [RExp.isSource, Bool.and_eq_true, Bool.and_eq_true] at hs
      obtain rfl := List.isEmpty_iff.mp hs.1.1
      cases hx
      exact .expr (xs := []) (ih D hR hs.1.2 _) (pl h2 hR hs.2)
  | decl hx _ h2 ih =>
      intro D hR hs p
      rw [RExp.isSource, Bool.and_eq_true, Bool.and_eq_true] at hs
      obtain rfl := List.isEmpty_iff.mp hs.1.1
      cases hx
      refine .decl (xs := []) (ih D hR hs.1.2 _) (pl h2 ?_ hs.2)
      rintro u v (⟨rfl, _⟩ | ⟨_, _, h⟩)
      · simp
      · simp [hR _ _ h]

theorem Plain.live {D : List LVar} {e : RExp} (h : Plain D e) (p : RExp → Bool)
    : Live p D (.e e) [] := by
  obtain ⟨e₀, hs, h⟩ := h
  exact h.live D (fun _ _ h => h) hs p

/-! ### Evaluation contexts -/

/-- The conditions at which `nextExp` stops. -/
def Stop (p : RExp → Bool) : Prop :=
  p = RExp.isValue ∨ p = RExp.isPlace ∨ p = RExp.isAssignVal

theorem Stop.value : Stop RExp.isValue := .inl rfl
theorem Stop.place : Stop RExp.isPlace := .inr (.inl rfl)
theorem Stop.assign : Stop RExp.isAssignVal := .inr (.inr rfl)

theorem Live.of_isValue {p q : RExp → Bool} {D : List LVar} {a : RExp} {Y}
    (h : Live p D (.e a) Y) (ha : a.isValue)
    : Y = [] ∧ Live q D (.e a) [] := by
  cases a <;> simp at ha
  cases h; exact ⟨rfl, .v⟩

theorem Live.of_stop {p q r : RExp → Bool} (hp : Stop p) {D : List LVar} {a : RExp} {Y}
    (h : Live q D (.e a) Y) (ha : p a)
    : Y = [] ∧ Live r D (.e a) [] := by
  rcases hp with rfl | rfl | rfl
  · exact h.of_isValue ha
  · cases a <;> simp at ha
    cases h; exact ⟨rfl, .x ‹_›⟩
  · induction a generalizing q r Y with
    | pv => cases h; exact ⟨rfl, .x ‹_›⟩
    | tuple es ih | arr es ih =>
        have key : ∀ {Y}, Live q D (.es es) Y → Y = [] ∧ Live r D (.es es) [] := by
          simp only [RExp.isAssignVal, RExp.isPlace, Bool.false_or, List.all_eq_true,
            List.mem_attach, forall_const, Subtype.forall] at ha
          clear h
          intro Y h
          induction es generalizing Y with
          | nil => cases h; exact ⟨rfl, .nil⟩
          | cons a es ih' =>
              cases h with
              | cons h1 h2 _ =>
                  obtain ⟨rfl, h3⟩ := ih a (by simp) (r := r) h1 (ha a (by simp))
                  obtain ⟨rfl, h4⟩ := ih' (fun b hb => ih b (by simp [hb]))
                    (fun b hb => ha b (by simp [hb])) h2
                  exact ⟨rfl, .cons h3 h4 (.inl rfl)⟩
        cases h
        rename_i h
        obtain ⟨rfl, h'⟩ := key h
        exact ⟨rfl, by constructor; exact h'⟩
    | _ => simp [RExp.isAssignVal, RExp.isPlace] at ha

theorem Live.of_all {p : RExp → Bool} (hp : Stop p) {l : List RExp} {q : RExp → Bool}
    {D Y} (h : Live q D (.es l) Y) (hl : l.all p)
    : Y = [] ∧ ∀ q, Live q D (.es l) [] := by
  induction l generalizing Y with
  | nil => cases h; exact ⟨rfl, fun _ => .nil⟩
  | cons a l ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hl
      cases h with
      | cons h1 h2 _ =>
          obtain ⟨rfl, h4⟩ := ih h2 hl.2
          have h3 := fun r => (h1.of_stop hp hl.1 (r := r)).2
          obtain ⟨rfl, _⟩ := h1.of_stop hp hl.1 (r := q)
          exact ⟨rfl, fun q => .cons (h3 q) (h4 q) (.inl rfl)⟩

/-- Without open blocks, it does not matter where `nextExp` stops. -/
theorem Live.any_stop {p D s Y} (h : Live p D s Y) (hY : Y = []) (q) : Live q D s [] := by
  induction h with
  | op h1 h2 h _ _ | assign h1 h2 h _ _ =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hY
      first | exact .op h1 h2 (.inl rfl) | exact .assign h1 h2 (.inl rfl)
  | index h1 h2 h ih1 _ =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hY
      exact .index (ih1 rfl) h2 (.inl rfl)
  | cons h1 h2 h ih1 ih2 =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hY
      exact .cons (ih1 rfl) (ih2 rfl) (.inl rfl)
  | arr h ih => exact .arr (ih hY)
  | tuple h ih => exact .tuple (ih hY)
  | block h => rw [← hY]; exact .block h
  | expr h h2 => rw [← hY]; exact .expr h h2
  | decl h h2 => rw [← hY]; exact .decl h h2
  | mtch h h2 => subst hY; exact .mtch h h2
  | lframe h h2 => subst hY; exact .lframe h h2
  | ife h h2 h3 => subst hY; exact .ife h h2 h3
  | _ =>
      try subst hY
      first | (constructor; assumption) | constructor

/--
  What evaluation has to know about the subexpression `r` that is evaluated next, and its hole `H`, in an
  expression with the scopes `Y`: `r` has the inner scopes `Y2`, and the scopes `Y1` around it stay if `r`
  is replaced.
-/
def Split (p : RExp → Bool) (D : List LVar) (Y : List (List LVar)) (r : RExp)
    (H : HoleExp) (N : Prop)
    : Prop :=
  ∃ D' Y1 Y2,
    (∀ q, Live q D' (.e r) Y2)
    ∧ Y = Y1 ++ Y2
    ∧ (∀ x ∈ D', x ∈ D ∨ ∃ g ∈ Y1, x ∈ g)
    ∧ (r.leavesBlock → Y1 = [])
    ∧ (N → ∀ m Z, (∀ q, Live q D' (.e m) Z) → Live p D (.e (H m)) (Y1 ++ Z))

theorem Split.self {p D e Y N} (h : ∀ q, Live q D (.e e) Y) : Split p D Y e id N :=
  ⟨D, [], Y, h, rfl, fun _ h => .inl h, fun _ => rfl, fun _ _ _ h => h p⟩

theorem Split.sub {p p' D Y r H} {f : HoleExp} {N N' : Prop} (h : Split p' D Y r H N')
    (hN : N → N') (hf : N → ∀ m Z, Live p' D (.e m) Z → Live p D (.e (f m)) Z)
    : Split p D Y r (f ∘ H) N := by
  obtain ⟨D', Y1, Y2, h1, h2, h3, h4, h5⟩ := h
  exact ⟨D', Y1, Y2, h1, h2, h3, h4, fun hn m Z hm => hf hn _ _ (h5 (hN hn) m Z hm)⟩

theorem Split.scope {p p' D Y r H} {xs : List LVar} {f : HoleExp} {N N' : Prop}
    (h : Split p' (xs ++ D) Y r H N') (hN : N → N') (hr : ¬ r.leavesBlock)
    (hf : ∀ m Z, Live p' (xs ++ D) (.e m) Z → Live p D (.e (f m)) (addScope xs Z))
    : Split p D (addScope xs Y) r (f ∘ H) N := by
  obtain ⟨D', Y1, Y2, h1, rfl, h3, h4, h5⟩ := h
  refine ⟨D', addScope xs Y1, Y2, h1, addScope_append .., fun x hx => ?_, fun h => absurd h hr,
    fun hn m Z hm => ?_⟩
  · rw [mem_addScope]
    rcases h3 x hx with h | h
    · rcases List.mem_append.mp h with h | h
      · exact .inr (.inl h)
      · exact .inl h
    · exact .inr (.inr h)
  · rw [← addScope_append]; exact hf _ _ (h5 (hN hn) m Z hm)

/-! ### Normalized expressions -/

/-- The parts of a normalized expression are normalized. -/
theorem normalized_tuple {es : List RExp} (h : (RExp.tuple es).normalize = .tuple es)
    : es.map RExp.normalize = es := by
  rw [RExp.normalize] at h
  simp only [List.attach_map_val (f := RExp.normalize)] at h
  split at h
  · cases h
  · injection h

theorem normalized_arr {es : List RExp} (h : (RExp.arr es).normalize = .arr es)
    : es.map RExp.normalize = es := by
  rw [RExp.normalize] at h
  simp only [List.attach_map_val (f := RExp.normalize)] at h
  split at h
  · cases h
  · injection h

theorem normalized_call {f : String} {es : List RExp}
    (h : (RExp.call f es).normalize = .call f es)
    : es.map RExp.normalize = es := by
  rw [RExp.normalize] at h
  simpa only [List.attach_map_val (f := RExp.normalize), RExp.call.injEq, true_and] using h

/-- Proves that a part of a normalized expression is normalized. -/
macro "normalized" : tactic =>
  `(tactic| (intro h; simp [RExp.normalize, RStmt.normalize] at h; simp [h]))

/--
  `nextExp` splits an expression at its open blocks. The redex can be replaced if the expression is
  normalized.
-/
theorem Live.nextExp {p D s Y} (h : Live p D s Y) (hp : Stop p)
    : match (generalizing := false) s with
      | .e e =>
          Split p D Y (_root_.nextExp e p).1 (_root_.nextExp e p).2 (e.normalize = e)
      | .es l =>
          ∀ pre a post,
            splitExprList l p = (pre, some a, post)
            → Split p D Y (_root_.nextExp a p).1 (_root_.nextExp a p).2 (a.normalize = a)
              ∧ (l.map RExp.normalize = l → a.normalize = a)
              ∧ (l.map RExp.normalize = l
                  → ∀ m Z, Live p D (.e m) Z → Live p D (.es (pre ++ [m] ++ post)) Z)
      | .arms _ => True := by
  induction h with
  | v => simp only; rw [nextExp.eq_def]; exact .self fun _ => .v
  | x h => simp only; rw [nextExp.eq_def]; exact .self fun _ => .x h
  | get => simp only; rw [nextExp.eq_def]; exact .self fun _ => .get
  | panic => simp only; rw [nextExp.eq_def]; exact .self fun _ => .panic
  | cont => simp only; rw [nextExp.eq_def]; exact .self fun _ => .cont
  | loop h => simp only; rw [nextExp.eq_def]; exact .self fun _ => .loop h
  | nil => intro _ _ _ h; simp [splitExprList] at h
  | not h ih =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .not h
      · exact (ih .value).sub (by normalized) fun _ _ _ hm => .not hm
  | ret h ih =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .ret h
      · exact (ih .value).sub (by normalized) fun _ _ _ hm => .ret hm
  | brk h ih =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .brk h
      · exact (ih .value).sub (by normalized) fun _ _ _ hm => .brk hm
  | enumerate h ih =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .enumerate h
      · exact (ih .value).sub (by normalized) fun _ _ _ hm => .enumerate hm
  | tplField h ih =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .tplField h
      · exact (ih .value).sub (by normalized) fun _ _ _ hm => .tplField hm
  | refS h ih =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .refS h
      · exact (ih .place).sub (by normalized) fun _ _ _ hm => .refS hm
  | refM h ih =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .refM h
      · exact (ih .place).sub (by normalized) fun _ _ _ hm => .refM hm
  | lframe h1 h2 ih =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .lframe h1 h2
      dsimp only
      split
      · exact .self fun _ => .lframe h1 h2
      · exact (ih .value).sub (by normalized) fun _ _ _ hm => .lframe h1 hm
  | ife h1 h2 h3 ih =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .ife h1 h2 h3
      · exact (ih .value).sub (by normalized) fun _ _ _ hm => .ife hm h2 h3
  | mtch h1 h2 ih =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .mtch h1 h2
      · exact (ih .value).sub (by normalized) fun _ _ _ hm => .mtch hm h2
  | block h ih =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .block h
      dsimp only
      split
      · exact .self fun _ => .block h
      · exact (ih .value).scope (by normalized) ‹_› fun _ _ hm => .block hm
  | expr h h2 ih =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .expr h h2
      dsimp only
      split
      · exact .self fun _ => .expr h h2
      · exact (ih .value).scope (f := fun x => .block (.expr x :: _) _ _) (by normalized) ‹_› fun _ _ hm => .expr hm h2
  | decl h h2 ih =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .decl h h2
      dsimp only
      split
      · exact .self fun _ => .decl h h2
      · exact (ih .value).scope (f := fun x => .block (.decl _ x :: _) _ _) (by normalized) ‹_› fun _ _ hm => .decl hm h2
  | @op _ _ _ b _ _ o h1 h2 h ih1 ih2 =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .op h1 h2 h
      split
      · obtain rfl := h.resolve_right ‹_›
        rw [List.append_nil]
        exact (ih1 .value).sub (f := fun x => .op x o b) (by normalized) fun _ _ Z hm => by
          simpa using Live.op hm h2 (.inl rfl)
      · rename_i hv
        have hv := Decidable.not_not.mp hv
        obtain ⟨rfl, _⟩ := h1.of_isValue (q := RExp.isValue) hv
        exact (ih2 .value).sub (by normalized) fun _ _ _ hm => .op h1 hm (.inr hv)
  | @index p _ _ _ _ _ h1 h2 h ih1 ih2 =>
      simp only
      rw [_root_.nextExp]
      split
      · rename_i hv
        have h3 := fun q => (h1.of_stop hp hv.1 (r := q)).2
        obtain ⟨rfl, _⟩ := h1.of_stop hp hv.1 (r := p)
        obtain ⟨rfl, _⟩ := h2.of_isValue (q := p) hv.2
        exact .self fun q => .index (h3 q) h2 (.inl rfl)
      split
      · obtain rfl := h.resolve_right fun h => ‹¬ _› h.1
        rw [List.append_nil]
        refine (ih1 hp).sub (f := (.index · _)) ?_ fun _ _ Z hm => ?_
        · normalized
        · simpa using Live.index hm h2 (.inl rfl)
      · rename_i hv
        have hv := Decidable.not_not.mp hv
        obtain ⟨rfl, _⟩ := h1.of_stop hp hv (r := p)
        exact (ih2 .value).sub (by normalized) fun hn _ _ hm => .index h1 hm (.inr ⟨hv, by
          simp [RExp.normalize] at hn; exact hn.1⟩)
  | @assign _ _ _ _ _ _ h1 h2 h ih1 ih2 =>
      simp only
      rw [_root_.nextExp]
      split
      · exact .self fun _ => .assign h1 h2 h
      split
      · obtain rfl := h.resolve_right ‹_›
        rw [List.append_nil]
        exact (ih2 .value).sub (by normalized) fun _ _ Z hm => by simpa using Live.assign h1 hm (.inl rfl)
      · rename_i hv
        have hv := Decidable.not_not.mp hv
        obtain ⟨rfl, _⟩ := h2.of_isValue (q := RExp.isValue) hv
        exact (ih1 .assign).sub (by normalized) fun _ _ _ hm => .assign hm h2 (.inr hv)
  | @arr p _ es _ h ih =>
      simp only
      by_cases hl : es.all p
      · rw [_root_.nextExp, ite_eq_left hl]
        obtain ⟨rfl, h'⟩ := h.of_all hp hl
        exact .self fun q => .arr (h' q)
      · obtain ⟨pre, a, post, hs⟩ := splitExprList_some hl
        rw [nextExp_arr_split _ _ _ _ _ hs]
        obtain ⟨h1, h2, h3⟩ := ih hp _ _ _ hs
        exact h1.sub (f := fun x => .arr (pre ++ [x] ++ post)) (fun h => h2 (normalized_arr h))
          fun h _ _ hm => .arr (h3 (normalized_arr h) _ _ hm)
  | @tuple p _ es _ h ih =>
      simp only
      by_cases hl : es.all p
      · rw [_root_.nextExp, ite_eq_left hl]
        obtain ⟨rfl, h'⟩ := h.of_all hp hl
        exact .self fun q => .tuple (h' q)
      · obtain ⟨pre, a, post, hs⟩ := splitExprList_some hl
        rw [nextExp_tuple_split _ _ _ _ _ hs]
        obtain ⟨h1, h2, h3⟩ := ih hp _ _ _ hs
        exact h1.sub (f := fun x => .tuple (pre ++ [x] ++ post)) (fun h => h2 (normalized_tuple h))
          fun h _ _ hm => .tuple (h3 (normalized_tuple h) _ _ hm)
  | @call _ es _ _ f h ih =>
      simp only
      by_cases hl : es.all RExp.isValue
      · rw [_root_.nextExp, ite_eq_left hl]
        exact .self fun q => .call h
      · obtain ⟨pre, a, post, hs⟩ := splitExprList_some hl
        rw [nextExp_call_split _ _ _ _ _ _ hs]
        obtain ⟨h1, h2, h3⟩ := ih .value _ _ _ hs
        exact h1.sub (f := fun x => .call f (pre ++ [x] ++ post)) (fun h => h2 (normalized_call h))
          fun h _ _ hm => .call (h3 (normalized_call h) _ _ hm)
  | @cons p _ a _ _ _ h1 h2 h ih1 ih2 =>
      intro pre b post hs
      rw [splitExprList] at hs
      split at hs
      · rename_i ha
        cases hs' : splitExprList _ p with | mk pre' o
        obtain ⟨o, post'⟩ := o
        rw [hs'] at hs
        simp only [Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        obtain ⟨rfl, _⟩ := h1.of_stop hp ha (r := p)
        obtain ⟨h3, h4, h5⟩ := ih2 hp _ _ _ hs'
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨h3, fun h => h4 h.2, fun h m Z hm => .cons h1 (h5 h.2 m Z hm) (.inr ⟨ha, h.1⟩)⟩
      · rename_i ha
        cases hs
        obtain rfl := h.resolve_right fun h => ha h.1
        rw [List.append_nil]
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨ih1 hp, fun h => h.1, fun _ m Z hm => by simpa using Live.cons hm h2 (.inl rfl)⟩

/-! ### Redexes -/

/-- Redexes in an expression at which `nextExp` stops, although it is not a value. -/
def Inert : RExp → Prop
  | .x _ | .tuple _ | .arr _ => True
  | _ => False

theorem nextExp_inert {e : RExp} {p : RExp → Bool} (hp : Stop p) (h : p e)
    : e.isValue
      ∨ Inert (nextExp e RExp.isValue).1
        ∧ (nextExp (nextExp e RExp.isValue).1 RExp.isValue).1
          = (nextExp e RExp.isValue).1 := by
  rcases hp with rfl | rfl | rfl
  · cases e <;> simp at h
    exact .inl rfl
  · cases e <;> simp at h
    exact .inr (by simp [nextExp, Inert])
  · refine .inr ?_
    induction e with
    | pv => simp [nextExp, Inert]
    | tuple es ih =>
        simp only [RExp.isAssignVal, RExp.isPlace, Bool.false_or, List.all_eq_true,
          List.mem_attach, forall_const, Subtype.forall] at h
        by_cases hl : es.all RExp.isValue
        · rw [show (nextExp (.tuple es) RExp.isValue).1 = .tuple es by rw [nextExp, ite_eq_left hl]]
          exact ⟨trivial, by rw [nextExp, ite_eq_left hl]⟩
        · obtain ⟨pre, a, post, hs⟩ := splitExprList_some hl
          rw [nextExp_tuple_split _ _ _ _ _ hs]
          exact ih a (splitExprList_mem hs) (h a (splitExprList_mem hs))
    | arr es ih =>
        simp only [RExp.isAssignVal, RExp.isPlace, Bool.false_or, List.all_eq_true,
          List.mem_attach, forall_const, Subtype.forall] at h
        by_cases hl : es.all RExp.isValue
        · rw [show (nextExp (.arr es) RExp.isValue).1 = .arr es by rw [nextExp, ite_eq_left hl]]
          exact ⟨trivial, by rw [nextExp, ite_eq_left hl]⟩
        · obtain ⟨pre, a, post, hs⟩ := splitExprList_some hl
          rw [nextExp_arr_split _ _ _ _ _ hs]
          exact ih a (splitExprList_mem hs) (h a (splitExprList_mem hs))
    | _ => simp [RExp.isAssignVal, RExp.isPlace] at h

/--
  The expression that `nextExp` finds is a redex, or a place or list of places. In the second case, the
  redex in it is inert.
-/
theorem nextExp_twice (e : RExp) (p : RExp → Bool) (hp : Stop p)
    : (nextExp (nextExp e p).1 RExp.isValue).1 = (nextExp e p).1
      ∨ Inert (nextExp (nextExp e p).1 RExp.isValue).1
        ∧ (nextExp (nextExp (nextExp e p).1 RExp.isValue).1 RExp.isValue).1
          = (nextExp (nextExp e p).1 RExp.isValue).1
        ∧ ∀ q D Y, Live q D (.e (nextExp e p).1) Y → Y = [] := by
  have hv := Stop.value; have hpl := Stop.place; have ha := Stop.assign
  fun_induction nextExp e p
    with
    | case33 _ _ hall _ _ hs' | case36 _ _ hall _ _ hs' | case44 _ _ _ hall _ _ hs' =>
      obtain ⟨_, _, _, h'⟩ := splitExprList_some hall
      simp [h'] at hs'
    | case31 p es h =>
      by_cases hl : es.all RExp.isValue
      · exact .inl (by rw [nextExp, ite_eq_left hl])
      · obtain ⟨pre, a, post, hs⟩ := splitExprList_some hl
        dsimp only
        rw [nextExp_tuple_split _ _ _ _ _ hs]
        have := nextExp_inert hp (List.all_eq_true.mp h a (splitExprList_mem hs))
        obtain ⟨h1, h2⟩ := this.resolve_left (by rw [splitExprList_stop hs]; simp)
        exact .inr ⟨h1, h2, fun q D Y hY => by cases hY; exact (Live.of_all hp ‹_› h).1⟩
    | case34 p es h =>
      by_cases hl : es.all RExp.isValue
      · exact .inl (by rw [nextExp, ite_eq_left hl])
      · obtain ⟨pre, a, post, hs⟩ := splitExprList_some hl
        dsimp only
        rw [nextExp_arr_split _ _ _ _ _ hs]
        have := nextExp_inert hp (List.all_eq_true.mp h a (splitExprList_mem hs))
        obtain ⟨h1, h2⟩ := this.resolve_left (by rw [splitExprList_stop hs]; simp)
        exact .inr ⟨h1, h2, fun q D Y hY => by cases hY; exact (Live.of_all hp ‹_› h).1⟩
    | case37 p a b h =>
        by_cases hl : a.isValue
        · exact .inl (by rw [nextExp, ite_eq_left ⟨hl, h.2⟩])
        · dsimp only
          rw [show (nextExp (.index a b) RExp.isValue).1 = (nextExp a RExp.isValue).1 by
            rw [nextExp, ite_eq_right (fun h => hl h.1), ite_eq_left hl]]
          obtain ⟨h1, h2⟩ := (nextExp_inert hp h.1).resolve_left hl
          refine .inr ⟨h1, h2, fun q D Y hY => ?_⟩
          cases hY with
          | index h3 h4 _ =>
              simp [(h3.of_stop hp h.1 (r := q)).1, (h4.of_isValue h.2 (q := q)).1]
    | _ =>
      first
      | (simp_all; done)
      | (rw [nextExp]; simp_all)

theorem decompose_of_self {e : RExp} (h : (nextExp e RExp.isValue).1 = e)
    : decompose e = (e, id) :=
  decompose_self e _ (Prod.ext h rfl)

/--
  Either `nextExp` already finds the redex, or the redex is inert, and there are no open blocks in the
  expression that `nextExp` finds.
-/
theorem decompose_cases (e : RExp)
    : decompose e = nextExp e RExp.isValue
      ∨ ∃ r H H',
          nextExp e RExp.isValue = (r, H)
          ∧ nextExp r RExp.isValue = ((decompose e).1, H')
          ∧ (decompose e).2 = H ∘ H'
          ∧ Inert (decompose e).1
          ∧ ∀ q D Y, Live q D (.e r) Y → Y = [] := by
  rcases hn : nextExp e RExp.isValue with ⟨r, he⟩
  have h2 := nextExp_twice e RExp.isValue .value
  rw [hn] at h2
  dsimp only at h2
  by_cases hid : r = e
  · subst hid
    rw [decompose_of_self (by rw [hn])]
    have := nextExp_self_hole r RExp.isValue (by rw [hn])
    rw [hn] at this
    exact .inl (by rw [← this])
  rw [decompose_step e r he hn hid]
  rcases h2 with h2 | ⟨h2, h3, h4⟩
  · rw [decompose_of_self h2]; exact .inl rfl
  by_cases hr : (nextExp r RExp.isValue).1 = r
  · rw [decompose_of_self hr]; exact .inl rfl
  · rw [decompose_step r _ _ rfl hr, decompose_of_self h3]
    exact .inr ⟨r, he, _, rfl, rfl, rfl, h2, h4⟩

/-- The expression that `nextExp` finds in a normalized expression is normalized. -/
theorem nextExp_normalized (e : RExp) (p : RExp → Bool) (h : e.normalize = e)
    : (nextExp e p).1.normalize = (nextExp e p).1 := by
  fun_induction nextExp e p with
  | case33 _ _ hall _ _ hs' | case36 _ _ hall _ _ hs' | case44 _ _ _ hall _ _ hs' =>
    obtain ⟨_, _, _, h'⟩ := splitExprList_some hall
    simp [h'] at hs'
  | case32 =>
    rename_i ih
    simp only [‹nextExp _ _ = (_, _)›] at ih
    exact ih (map_normalize_eq_self (normalized_tuple h) _ ‹_ ∈ _›)
  | case35 =>
    rename_i ih
    simp only [‹nextExp _ _ = (_, _)›] at ih
    exact ih (map_normalize_eq_self (normalized_arr h) _ ‹_ ∈ _›)
  | case43 =>
    rename_i ih
    simp only [‹nextExp _ _ = (_, _)›] at ih
    exact ih (map_normalize_eq_self (normalized_call h) _ ‹_ ∈ _›)
  | _ =>
    first
    | exact h
    | (rename_i ih
       simp only [‹nextExp _ _ = (_, _)›] at ih
       refine ih ?_
       simp [RExp.normalize, RStmt.normalize] at h
       simp [h])

/-- `Live.nextExp` for the redex `r`. No rule applies to an inert `r` other than (5). -/
theorem Live.decompose {D : List LVar} {e : RExp} {Y} (h : Live RExp.isValue D (.e e) Y)
    : ∃ D' Y1 Y2,
        (∀ q, Live q D' (.e (_root_.decompose e).1) Y2)
        ∧ Y = Y1 ++ Y2
        ∧ (∀ x ∈ D', x ∈ D ∨ ∃ g ∈ Y1, x ∈ g)
        ∧ ((_root_.decompose e).1.leavesBlock → Y1 = [])
        ∧ (e.normalize = e
            → ∀ m Z,
                (∀ q, Live q D' (.e m) Z)
                → (Inert (_root_.decompose e).1 → Z = [])
                → Live RExp.isValue D (.e ((_root_.decompose e).2 m)) (Y1 ++ Z)) := by
  have h1 : Split _ _ _ _ _ _ := h.nextExp .value
  rcases decompose_cases e with hd | ⟨r, H, H', hn, hn', hd, hi, hr⟩
  · rw [hd]
    obtain ⟨D1, Y1, Y2, h1, h2, h3, h4, h5⟩ := h1
    exact ⟨D1, Y1, Y2, h1, h2, h3, h4, fun hn m Z hm _ => h5 hn m Z hm⟩
  rw [hn] at h1
  obtain ⟨D1, Y1, Y2, h1, rfl, hD, -, hr1⟩ := h1
  have h2 : Split _ _ _ _ _ _ := (h1 RExp.isValue).nextExp .value
  rw [hn'] at h2
  obtain rfl := hr _ _ _ (h1 RExp.isValue)
  obtain ⟨D2, Z1, Z2, h2, hz, hD', -, hr2⟩ := h2
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hz.symm
  refine ⟨D2, Y1, [], h2, rfl, fun x hx => ?_, fun h => ?_, fun hn m Z hm hZ => ?_⟩
  · rcases hD' x hx with h | ⟨g, hg, h⟩
    · exact hD x h
    · cases hg
  · exfalso
    generalize (_root_.decompose e).1 = q at hi h
    cases q <;> simp [Inert, RExp.leavesBlock] at hi h
  · obtain rfl := hZ hi
    rw [hd]
    have hnr : r.normalize = r := by
      have := nextExp_normalized e RExp.isValue hn
      rwa [‹_root_.nextExp e RExp.isValue = _›] at this
    exact hr1 hn _ _ fun q => (hr2 hnr m [] hm).any_stop rfl q

/-! ### Waiting for the result of a call -/

theorem Stop.not_get {p : RExp → Bool} (hp : Stop p) {a : RExp} {i : CId} (h : p a)
    : (nextExp a p).1 ≠ .get i := by
  rcases hp with rfl | rfl | rfl <;> cases a <;>
    simp [RExp.isAssignVal, RExp.isPlace] at h <;> simp [nextExp]
  all_goals rw [ite_eq_left (by simpa [RExp.isAssignVal, RExp.isPlace] using h)]; simp

theorem Stop.of_get {p : RExp → Bool} (hp : Stop p) {a : RExp} {i : CId}
    (h : (nextExp a p).1 = .get i)
    : p a = false :=
  Bool.eq_false_iff.mpr fun h' => hp.not_get h' h

theorem splitExprList_replace {l pre post : List RExp} {a b : RExp} {p : RExp → Bool}
    (h : splitExprList l p = (pre, some a, post)) (hb : p b = false)
    : splitExprList (pre ++ [b] ++ post) p = (pre, some b, post) := by
  induction l generalizing pre with
  | nil => simp [splitExprList] at h
  | cons c l ih =>
      rw [splitExprList] at h
      split at h
      · rcases hs : splitExprList l p with ⟨pre', o, post'⟩
        rw [hs] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [List.cons_append]
        rw [splitExprList, ite_eq_left ‹_›, ih hs]
      · cases h
        simp [splitExprList, hb]

/-- If `?i` replaces the redex, then it is the next redex. -/
theorem nextExp_get (e : RExp) (p : RExp → Bool) (hp : Stop p) (i : CId)
    : (nextExp ((nextExp e p).2 (.get i)) p).1 = .get i := by
  have hv := Stop.value; have hpl := Stop.place; have ha := Stop.assign
  fun_induction nextExp e p with
  | case33 _ _ hall _ _ hs' | case36 _ _ hall _ _ hs' | case44 _ _ _ hall _ _ hs' =>
    obtain ⟨_, _, _, h'⟩ := splitExprList_some hall
    simp [h'] at hs'
  | case4 | case7 | case10 | case13 | case15 | case17 | case18 | case22 | case25 | case26
  | case28 | case30 | case32 | case35 | case38 | case39 | case41 | case43 | case47 | case49
  | case52 | case54 =>
    rename_i ih
    have ih := ih ‹_›
    simp only [‹nextExp _ _ = (_, _)›] at ih
    have h' := Stop.of_get ‹_› ih
    dsimp only [Function.comp]
    first
    | (rw [nextExp]
       simp only [ih, h', RExp.leavesBlock, RExp.isBreakValOrContinue, Bool.false_eq_true,
         ite_false, false_and, and_false, not_false_eq_true, ite_true]
       done)
    | (rw [nextExp]
       simp only [ih, h', Decidable.not_not.mp ‹¬ ¬ _›, Bool.false_eq_true, ite_false,
         and_false, not_true_eq_false])
    | (rw [nextExp_tuple_split _ _ _ _ _ (splitExprList_replace ‹_› h')]; exact ih)
    | (rw [nextExp_arr_split _ _ _ _ _ (splitExprList_replace ‹_› h')]; exact ih)
    | (rw [nextExp_call_split _ _ _ _ _ _ (splitExprList_replace ‹_› h')]; exact ih)
  | _ => simp [nextExp]

/-- After an invocation, the next redex is the result of the call. -/
theorem decompose_get {e : RExp} (h : ¬ Inert (decompose e).1) (i : CId)
    : (decompose ((decompose e).2 (.get i))).1 = .get i := by
  have hd := (decompose_cases e).resolve_right fun ⟨_, _, _, _, _, _, hi, _⟩ => h hi
  have h1 := nextExp_get e RExp.isValue .value i
  rw [← hd] at h1
  rcases hn : nextExp ((decompose e).2 (.get i)) RExp.isValue with ⟨r, he⟩
  rw [hn] at h1
  dsimp only at h1
  subst h1
  by_cases hid : .get i = (decompose e).2 (.get i)
  · rw [← hid, decompose_of_self (by simp [nextExp])]
  · rw [decompose_step _ _ _ hn hid, decompose_of_self (by simp [nextExp])]
