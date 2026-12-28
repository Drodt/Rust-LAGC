import RustLAGC.Eval.Lemmas
import RustLAGC.Structures.State.Lemmas
import Mathlib.Data.List.Forall2

/-!
  Relations "equal up to names" on values, expressions and states, for the proof of Lemma 3.23, (53).

  Instead of a renaming, they use relations `A`, `B` and `C` between the variables, borrow identifiers
  and call identifiers of the two sides. These relate the names chosen so far, and grow whenever a rule
  picks a fresh name. Only at the end, they are extended to bijections.
-/

-- Some proofs handle several constructors at once, and not all of them need every tactic.
set_option linter.unusedTactic false

/-! ### Relations between names -/

/-- Every name is related to at most one name, in both directions. -/
def Inj (R : α → β → Prop) : Prop :=
  (∀ a b b', R a b → R a b' → b = b') ∧ ∀ a a' b, R a b → R a' b → a = a'

/-- `x` and `y` are related to each other and to nothing else; all others as in `R`. -/
def upd (R : α → β → Prop) (x : α) (y : β) (u : α) (v : β) : Prop :=
  u = x ∧ v = y ∨ u ≠ x ∧ v ≠ y ∧ R u v

theorem Inj.upd {R : α → β → Prop} (h : Inj R) (x : α) (y : β) : Inj (upd R x y) := by
  unfold _root_.upd
  constructor
  · rintro a b b' (⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩) (⟨h4, rfl⟩ | ⟨h4, h5, h6⟩)
    · rfl
    · exact absurd rfl h4
    · exact absurd h4 h1
    · exact h.1 _ _ _ h3 h6
  · rintro a a' b (⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩) (⟨rfl, h4⟩ | ⟨h4, h5, h6⟩)
    · rfl
    · exact absurd rfl h5
    · exact absurd h4 h2
    · exact h.2 _ _ _ h3 h6

theorem Inj.flip {R : α → β → Prop} (h : Inj R) : Inj (flip R) :=
  ⟨fun _ _ _ h1 h2 => h.2 _ _ _ h1 h2, fun _ _ _ h1 h2 => h.1 _ _ _ h1 h2⟩

theorem flip_upd (R : α → β → Prop) (x : α) (y : β)
    : flip (upd R x y) = upd (flip R) y x := by
  funext v u
  simp only [flip, upd, eq_iff_iff]
  tauto

theorem forall₂_flip {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l')
    : List.Forall₂ (flip R) l' l := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

/-! ### Values -/

@[simp]
def PlaceRel (A : LVar → LVar → Prop) : Place → Place → Prop
  | .pV x, .pV y => A x y
  | .pN p n, .pN q m => PlaceRel A p q ∧ n = m
  | .pI p f, .pI q g => PlaceRel A p q ∧ f = g
  | _, _ => False

mutual
  @[simp]
  def ValRel (A : LVar → LVar → Prop) (B : BId → BId → Prop) : Val → Val → Prop
    | .b x, .b y => x = y
    | .z x, .z y => x = y
    | .refS p b, .refS q c => PlaceRel A p q ∧ B b c
    | .refM p b, .refM q c => PlaceRel A p q ∧ B b c
    | .tuple vs, .tuple ws => ValsRel A B vs ws
    | .arr vs, .arr ws => ValsRel A B vs ws
    | _, _ => False

  @[simp]
  def ValsRel (A : LVar → LVar → Prop) (B : BId → BId → Prop) : List Val → List Val → Prop
    | [], [] => True
    | v :: vs, w :: ws => ValRel A B v w ∧ ValsRel A B vs ws
    | _, _ => False
end

theorem valsRel_iff {A B vs ws}
    : ValsRel A B vs ws ↔ List.Forall₂ (ValRel A B) vs ws := by
  induction vs generalizing ws <;> cases ws <;> simp [*]

theorem PlaceRel.mono {A A' : LVar → LVar → Prop} (hA : ∀ x y, A x y → A' x y) {p q}
    (h : PlaceRel A p q)
    : PlaceRel A' p q := by
  induction p generalizing q <;> cases q <;> simp_all

theorem PlaceRel.symm {A : LVar → LVar → Prop} {p q} (h : PlaceRel A p q)
    : PlaceRel (flip A) q p := by
  induction p generalizing q <;> cases q <;> simp_all [flip]

theorem PlaceRel.right_unique {A : LVar → LVar → Prop} (hA : Inj A) {p q q'}
    (h : PlaceRel A p q) (h' : PlaceRel A p q')
    : q = q' := by
  induction p generalizing q q' <;> cases q <;> cases q' <;> simp only [PlaceRel] at h h'
  · rw [hA.1 _ _ _ h h']
  all_goals rename_i ih _ _ _ _; rw [ih h.1 h'.1, ← h.2, ← h'.2]

theorem PlaceRel.refl {A : LVar → LVar → Prop} (p : Place) (h : A p.root p.root)
    : PlaceRel A p p := by
  induction p <;> simp_all

theorem ValRel.mono {A A' : LVar → LVar → Prop} {B B' : BId → BId → Prop}
    (hA : ∀ x y, A x y → A' x y) {v w : Val} (h : ValRel A B v w)
    (hB : ∀ b c, B b c → v.containsBId b → w.containsBId c → B' b c)
    : ValRel A' B' v w := by
  induction v using Val.induction generalizing w with
  | tuple vs ih | arr vs ih =>
      cases w <;> simp only [ValRel, valsRel_iff] at h ⊢
      rename_i ws
      simp at hB
      induction h with
      | nil => exact .nil
      | cons h _ ih' =>
          simp at ih hB
          exact .cons (ih.1 h (by grind)) (ih' ih.2 (by grind))
  | _ => cases w <;> simp_all <;> exact h.1.mono hA

theorem ValRel.symm {A : LVar → LVar → Prop} {B : BId → BId → Prop} {v w : Val}
    (h : ValRel A B v w)
    : ValRel (flip A) (flip B) w v := by
  induction v using Val.induction generalizing w with
  | tuple vs ih | arr vs ih =>
      cases w <;> simp only [ValRel, valsRel_iff] at h ⊢
      induction h with
      | nil => exact .nil
      | cons h _ ih' =>
          simp at ih
          exact .cons (ih.1 h) (ih' ih.2)
  | _ => cases w <;> simp_all [flip] <;> exact h.1.symm

theorem ValRel.right_unique {A : LVar → LVar → Prop} {B : BId → BId → Prop} (hA : Inj A)
    (hB : Inj B) {v w w' : Val} (h : ValRel A B v w) (h' : ValRel A B v w')
    : w = w' := by
  induction v using Val.induction generalizing w w' with
  | tuple vs ih | arr vs ih =>
      cases w <;> cases w' <;> simp only [ValRel, valsRel_iff] at h h'
      rename_i ws ws'
      congr 1
      induction h generalizing ws' with
      | nil => cases h'; rfl
      | cons h _ ih' =>
          cases h' with
          | cons h1 h2 =>
              simp at ih
              rw [ih.1 h h1, ih' ih.2 _ h2]
  | _ =>
      cases w <;> cases w' <;> simp_all
      all_goals exact ⟨h.1.right_unique hA h'.1, hB.1 _ _ _ h.2 h'.2⟩

/-- A value is related to itself if its names are. -/
theorem ValRel.refl {A : LVar → LVar → Prop} {B : BId → BId → Prop} (v : Val)
    (hA : ∀ x ∈ v.refVars, A x x) (hB : v.hasRef → ∀ b, B b b)
    : ValRel A B v v := by
  induction v using Val.induction with
  | tuple vs ih | arr vs ih =>
      simp only [ValRel, valsRel_iff, List.forall₂_same]
      intro v hv
      refine ih v hv (fun x hx => hA x ?_) (fun h => hB ?_) <;> simp <;> exact ⟨v, hv, by assumption⟩
  | _ => simp_all <;> exact PlaceRel.refl _ hA

theorem Val.refVars_of_not_hasRef (v : Val) (h : v.hasRef = false) : v.refVars = [] := by
  induction v using Val.induction with
  | tuple vs ih | arr vs ih => simp_all
  | _ => simp_all

theorem ValRel.refl_source {A : LVar → LVar → Prop} {B : BId → BId → Prop} (v : Val)
    (h : v.hasRef = false)
    : ValRel A B v v :=
  .refl v (by simp [v.refVars_of_not_hasRef h]) (by simp [h])

theorem ValsRel.right_unique {A : LVar → LVar → Prop} {B : BId → BId → Prop} (hA : Inj A)
    (hB : Inj B) {v w w' : List Val} (h : List.Forall₂ (ValRel A B) v w)
    (h' : List.Forall₂ (ValRel A B) v w')
    : w = w' := by
  have : ValRel A B (.tuple v) (.tuple w) := by simpa [valsRel_iff] using h
  simpa using this.right_unique hA hB (w' := .tuple w') (by simpa [valsRel_iff] using h')

/-- Values without references match the same values on both sides. -/
theorem ValRel.eq_source_iff {A : LVar → LVar → Prop} {B : BId → BId → Prop} (hA : Inj A)
    (hB : Inj B) {u v w : Val} (hu : u.hasRef = false) (h : ValRel A B v w)
    : u = v ↔ u = w := by
  constructor
  · rintro rfl; exact (refl_source u hu).right_unique hA hB h
  · rintro rfl; exact (refl_source u hu).right_unique hA.flip hB.flip h.symm

/-! ### Expressions -/

/-- The parts of an expression that `Alpha` relates. -/
inductive Syn where
  | e : RExp → Syn
  | es : List RExp → Syn
  | arms : List RArm → Syn

/-- The variables `xs` of a pattern are related to themselves, all others as in `R`. -/
def updSame (R : LVar → LVar → Prop) (xs : List LVar) (u v : LVar) : Prop :=
  u = v ∧ u ∈ xs ∨ u ∉ xs ∧ v ∉ xs ∧ R u v

/--
  Two expressions are equal up to names: values are related by `V`, call identifiers by `C`, free
  variables by `R`, and bound variables if they belong to related declarations.

  The scope `xs` of a block contains variables of the state, so they are related like free variables, even
  if the block declares a variable of the same name later on. Hence the last premise of `expr` and `decl`
  is about the rest of the block without its scope, see `Alpha.withScope`.

  Patterns are equal, because evaluation never renames them in an expression.
-/
inductive Alpha (V : Val → Val → Prop) (C : CId → CId → Prop)
    : (LVar → LVar → Prop) → Syn → Syn → Prop where
  | v (h : V v w) : Alpha V C R (.e (.v v)) (.e (.v w))
  | x (h : R x y) : Alpha V C R (.e (.x x)) (.e (.x y))
  | get (h : C i j) : Alpha V C R (.e (.get i)) (.e (.get j))
  | panic : Alpha V C R (.e .panic) (.e .panic)
  | cont : Alpha V C R (.e (.cont l)) (.e (.cont l))
  | not (h : Alpha V C R (.e e) (.e e')) : Alpha V C R (.e (.not e)) (.e (.not e'))
  | refS (h : Alpha V C R (.e e) (.e e')) : Alpha V C R (.e (.refS e)) (.e (.refS e'))
  | refM (h : Alpha V C R (.e e) (.e e')) : Alpha V C R (.e (.refM e)) (.e (.refM e'))
  | ret (h : Alpha V C R (.e e) (.e e')) : Alpha V C R (.e (.ret e)) (.e (.ret e'))
  | loop (h : Alpha V C R (.e e) (.e e')) : Alpha V C R (.e (.loop l e)) (.e (.loop l e'))
  | brk (h : Alpha V C R (.e e) (.e e')) : Alpha V C R (.e (.brk l e)) (.e (.brk l e'))
  | enumerate (h : Alpha V C R (.e e) (.e e'))
    : Alpha V C R (.e (.enumerate e n)) (.e (.enumerate e' n))
  | tplField (h : Alpha V C R (.e e) (.e e'))
    : Alpha V C R (.e (.tplField e n)) (.e (.tplField e' n))
  | op (h1 : Alpha V C R (.e e1) (.e e1')) (h2 : Alpha V C R (.e e2) (.e e2'))
    : Alpha V C R (.e (.op e1 o e2)) (.e (.op e1' o e2'))
  | assign (h1 : Alpha V C R (.e e1) (.e e1')) (h2 : Alpha V C R (.e e2) (.e e2'))
    : Alpha V C R (.e (.assign e1 e2)) (.e (.assign e1' e2'))
  | index (h1 : Alpha V C R (.e e1) (.e e1')) (h2 : Alpha V C R (.e e2) (.e e2'))
    : Alpha V C R (.e (.index e1 e2)) (.e (.index e1' e2'))
  | lframe (h1 : Alpha V C R (.e e1) (.e e1')) (h2 : Alpha V C R (.e e2) (.e e2'))
    : Alpha V C R (.e (.lframe l e1 e2)) (.e (.lframe l e1' e2'))
  | ife (h1 : Alpha V C R (.e e1) (.e e1')) (h2 : Alpha V C R (.e e2) (.e e2'))
    (h3 : Alpha V C R (.e e3) (.e e3'))
    : Alpha V C R (.e (.ife e1 e2 e3)) (.e (.ife e1' e2' e3'))
  | arr (h : Alpha V C R (.es es) (.es es')) : Alpha V C R (.e (.arr es)) (.e (.arr es'))
  | tuple (h : Alpha V C R (.es es) (.es es'))
    : Alpha V C R (.e (.tuple es)) (.e (.tuple es'))
  | call (h : Alpha V C R (.es es) (.es es'))
    : Alpha V C R (.e (.call f es)) (.e (.call f es'))
  | block (hx : List.Forall₂ R xs xs') (h : Alpha V C R (.e e) (.e e'))
    : Alpha V C R (.e (.block [] e xs)) (.e (.block [] e' xs'))
  | expr (hx : List.Forall₂ R xs xs') (h1 : Alpha V C R (.e e1) (.e e1'))
    (h2 : Alpha V C R (.e (.block s e)) (.e (.block s' e')))
    : Alpha V C R (.e (.block (.expr e1 :: s) e xs))
        (.e (.block (.expr e1' :: s') e' xs'))
  | decl (hx : List.Forall₂ R xs xs') (h1 : Alpha V C R (.e e1) (.e e1'))
    (h2 : Alpha V C (upd R x y) (.e (.block s e)) (.e (.block s' e')))
    : Alpha V C R (.e (.block (.decl x e1 :: s) e xs))
        (.e (.block (.decl y e1' :: s') e' xs'))
  | mtch (h1 : Alpha V C R (.e e) (.e e')) (h2 : Alpha V C R (.arms as) (.arms as'))
    : Alpha V C R (.e (.mtch e as)) (.e (.mtch e' as'))
  | nil : Alpha V C R (.es []) (.es [])
  | cons (h1 : Alpha V C R (.e e) (.e e')) (h2 : Alpha V C R (.es es) (.es es'))
    : Alpha V C R (.es (e :: es)) (.es (e' :: es'))
  | noArms : Alpha V C R (.arms []) (.arms [])
  | arm (hs : pat.isSource) (ha : pat.altsAgree)
    (h1 : Alpha V C (updSame R pat.vars) (.e e) (.e e'))
    (h2 : Alpha V C R (.arms as) (.arms as'))
    : Alpha V C R (.arms (⟨pat, e⟩ :: as)) (.arms (⟨pat, e'⟩ :: as'))

/-- `b` occurs in a value of the expression(s). -/
def Syn.containsBId : Syn → BId → Prop
  | .e a, b => a.containsBId b
  | .es l, b => ∃ a ∈ l, a.containsBId b
  | .arms l, b => ∃ a ∈ l, a.pat.containsBId b ∨ a.body.containsBId b

theorem upd_mono {R R' : α → β → Prop} (h : ∀ u v, R u v → R' u v) (x y)
    : ∀ u v, upd R x y u v → upd R' x y u v := by
  unfold upd; grind

theorem updSame_mono {R R' : LVar → LVar → Prop} (h : ∀ u v, R u v → R' u v) (xs)
    : ∀ u v, updSame R xs u v → updSame R' xs u v := by
  unfold updSame; grind

theorem Alpha.mono {V V' : Val → Val → Prop} {C C' : CId → CId → Prop} {R s t}
    (h : Alpha V C R s t) {R'} (hR : ∀ u v, R u v → R' u v) (hC : ∀ i j, C i j → C' i j)
    (hV
      : ∀ v w,
          V v w
          → (∀ b, v.containsBId b → s.containsBId b)
          → (∀ b, w.containsBId b → t.containsBId b)
          → V' v w)
    : Alpha V' C' R' s t := by
  induction h generalizing R' with
  | v h =>
      exact .v
        (hV _ _ h (by simp [Syn.containsBId, RExp.containsBId])
          (by simp [Syn.containsBId, RExp.containsBId]))
  | x h => exact .x (hR _ _ h)
  | get h => exact .get (hC _ _ h)
  | panic => exact .panic
  | cont => exact .cont
  | nil => exact .nil
  | noArms => exact .noArms
  | not _ ih | refS _ ih | refM _ ih | ret _ ih | loop _ ih | brk _ ih | enumerate _ ih
  | tplField _ ih | arr _ ih | tuple _ ih | call _ ih =>
      constructor
      refine ih hR fun v w h h1 h2 => hV v w h (fun b hb => ?_) (fun b hb => ?_)
      · have := h1 b hb; simpa [Syn.containsBId, RExp.containsBId] using this
      · have := h2 b hb; simpa [Syn.containsBId, RExp.containsBId] using this
  | ife _ _ _ ih1 ih2 ih3 =>
      constructor
      · refine ih1 hR fun v w h h1 h2 => hV v w h (fun b hb => ?_) (fun b hb => ?_) <;>
          simp [Syn.containsBId, RExp.containsBId] at h1 h2 ⊢ <;> simp [*]
      · refine ih2 hR fun v w h h1 h2 => hV v w h (fun b hb => ?_) (fun b hb => ?_) <;>
          simp [Syn.containsBId, RExp.containsBId] at h1 h2 ⊢ <;> simp [*]
      · refine ih3 hR fun v w h h1 h2 => hV v w h (fun b hb => ?_) (fun b hb => ?_) <;>
          simp [Syn.containsBId, RExp.containsBId] at h1 h2 ⊢ <;> simp [*]
  | op _ _ ih1 ih2 | assign _ _ ih1 ih2 | index _ _ ih1 ih2 | lframe _ _ ih1 ih2
  | mtch _ _ ih1 ih2 | cons _ _ ih1 ih2 =>
      constructor
      · refine ih1 hR fun v w h h1 h2 => hV v w h (fun b hb => ?_) (fun b hb => ?_) <;>
          simp [Syn.containsBId, RExp.containsBId] at h1 h2 ⊢ <;> simp [*]
      · refine ih2 hR fun v w h h1 h2 => hV v w h (fun b hb => ?_) (fun b hb => ?_) <;>
          simp [Syn.containsBId, RExp.containsBId] at h1 h2 ⊢ <;> grind
  | block hx _ ih =>
      refine .block (hx.imp hR) (ih hR fun v w h h1 h2 => hV v w h (fun b hb => ?_) (fun b hb => ?_))
      · have := h1 b hb; simpa [Syn.containsBId, RExp.containsBId] using this
      · have := h2 b hb; simpa [Syn.containsBId, RExp.containsBId] using this
  | expr hx _ _ ih1 ih2 =>
      refine .expr (hx.imp hR) ?_ ?_
      · refine ih1 hR fun v w h h1 h2 => hV v w h (fun b hb => ?_) (fun b hb => ?_) <;>
          simp [Syn.containsBId, RExp.containsBId] at h1 h2 ⊢ <;> simp [*]
      · refine ih2 hR fun v w h h1 h2 => hV v w h (fun b hb => ?_) (fun b hb => ?_) <;>
          simp [Syn.containsBId, RExp.containsBId] at h1 h2 ⊢ <;> grind
  | decl hx _ _ ih1 ih2 =>
      refine .decl (hx.imp hR) ?_ ?_
      · refine ih1 hR fun v w h h1 h2 => hV v w h (fun b hb => ?_) (fun b hb => ?_) <;>
          simp [Syn.containsBId, RExp.containsBId] at h1 h2 ⊢ <;> simp [*]
      · refine ih2 (upd_mono hR _ _) fun v w h h1 h2 =>
          hV v w h (fun b hb => ?_) (fun b hb => ?_) <;>
          simp [Syn.containsBId, RExp.containsBId] at h1 h2 ⊢ <;> simp [*]
  | arm hs ha _ _ ih1 ih2 =>
      refine .arm hs ha ?_ ?_
      · refine ih1 (updSame_mono hR _) fun v w h h1 h2 =>
          hV v w h (fun b hb => ?_) (fun b hb => ?_) <;>
          simp [Syn.containsBId] at h1 h2 ⊢ <;> simp [*]
      · refine ih2 hR fun v w h h1 h2 => hV v w h (fun b hb => ?_) (fun b hb => ?_) <;>
          simp [Syn.containsBId] at h1 h2 ⊢ <;> grind

theorem flip_updSame (R : LVar → LVar → Prop) (xs)
    : flip (updSame R xs) = updSame (flip R) xs := by
  funext v u
  simp only [flip, updSame, eq_iff_iff]
  grind

theorem Alpha.symm {V : Val → Val → Prop} {C : CId → CId → Prop} {R s t}
    (h : Alpha V C R s t)
    : Alpha (flip V) (flip C) (flip R) t s := by
  induction h with
  | block hx _ h => exact .block (forall₂_flip hx) h
  | expr hx _ _ h1 h2 => exact .expr (forall₂_flip hx) h1 h2
  | decl hx _ _ h1 h2 => rw [flip_upd] at h2; exact .decl (forall₂_flip hx) h1 h2
  | arm hs ha _ _ h1 h2 => rw [flip_updSame] at h1; exact .arm hs ha h1 h2
  | _ => constructor <;> assumption

/-! ### Renaming to fresh names -/

/-- `x` is declared in the expression(s). -/
def Syn.declares : Syn → LVar → Prop
  | .e a, x => x ∈ a.declVars
  | .es l, x => ∃ a ∈ l, x ∈ a.declVars
  | .arms l, x => ∃ a ∈ l, x ∈ a.pat.vars ∨ x ∈ a.body.declVars

theorem mem_declVars_block {st : RStmt} {s : List RStmt} {e : RExp} {xs : List RVar}
    {x : LVar}
    : x ∈ (RExp.block (st :: s) e xs).declVars
      ↔ x ∈ st.declVars ∨ x ∈ (RExp.block s e).declVars := by
  simp [RExp.declVars]
  grind

theorem mem_declVars_arm {a : RArm} {x : LVar}
    : x ∈ a.declVars ↔ x ∈ a.pat.vars ∨ x ∈ a.body.declVars := by
  cases a; simp

/-- The scope of a block can be exchanged. -/
theorem Alpha.withScope {V : Val → Val → Prop} {C : CId → CId → Prop} {R s s' e e' ys ys'}
    (h : Alpha V C R (.e (.block s e ys)) (.e (.block s' e' ys'))) {xs xs' : List RVar}
    (hx : List.Forall₂ R xs xs')
    : Alpha V C R (.e (.block s e xs)) (.e (.block s' e' xs')) := by
  cases h with
  | block _ h => exact .block hx h
  | expr _ h1 h2 => exact .expr hx h1 h2
  | decl _ h1 h2 => exact .decl hx h1 h2

/-- Renaming the scope of a block, on the left side. -/
theorem scope_rename_left {R S : LVar → LVar → Prop} {x X : LVar} {xs ys : List LVar}
    (h : List.Forall₂ R xs ys) (hS : ∀ u v, R u v → S (if u = x then X else u) v)
    : List.Forall₂ S (xs.map (fun z => if z = x then X else z)) ys := by
  rw [List.forall₂_map_left_iff]
  exact h.imp hS

def Syn.rename (x X : LVar) : Syn → Syn
  | .e a => .e (a.rename x X)
  | .es l => .es (l.map (·.rename x X))
  | .arms l => .arms (l.map (·.rename x X))

/--
  Renaming `x` to `X` on the left side, for an `X` that is not bound in the expression. `S` relates the
  new names.
-/
theorem Alpha.rename_left {V : Val → Val → Prop} {C : CId → CId → Prop} {R s t}
    (h : Alpha V C R s t) (x X : LVar) {S : LVar → LVar → Prop}
    (hS : ∀ u v, R u v → S (if u = x then X else u) v)
    (hX : ∀ v, R X v → x = X) (hd : ¬ s.declares X)
    : Alpha V C S (s.rename x X) t := by
  induction h generalizing S with
  | v h => simpa [Syn.rename, RExp.rename] using .v h
  | get h => simpa [Syn.rename, RExp.rename] using .get h
  | panic => simpa [Syn.rename, RExp.rename] using .panic
  | cont => simpa [Syn.rename, RExp.rename] using .cont
  | nil => simpa [Syn.rename] using .nil
  | noArms => simpa [Syn.rename] using .noArms
  | x h =>
      have := hS _ _ h
      simp only [Syn.rename, RExp.rename, beq_iff_eq]
      split <;> simp_all <;> exact .x this
  | not _ ih | refS _ ih | refM _ ih | ret _ ih | loop _ ih | brk _ ih | enumerate _ ih
  | tplField _ ih | arr _ ih | tuple _ ih | call _ ih =>
      simp only [Syn.rename, RExp.rename,
        List.attach_map_val (f := (RExp.rename · x X))]
      constructor
      exact ih hS hX (by simpa [Syn.declares, RExp.declVars] using hd)
  | block hx _ ih =>
      simp only [Syn.rename, RExp.rename, List.map_nil]
      exact .block (scope_rename_left hx hS)
        (ih hS hX (by simpa [Syn.declares, RExp.declVars] using hd))
  | ife _ _ _ ih1 ih2 ih3 =>
      simp only [Syn.rename, RExp.rename]
      simp [Syn.declares, RExp.declVars] at hd ih1 ih2 ih3
      exact .ife (ih1 hS hX hd.1) (ih2 hS hX hd.2.1) (ih3 hS hX hd.2.2)
  | op _ _ ih1 ih2 | assign _ _ ih1 ih2 | index _ _ ih1 ih2 | lframe _ _ ih1 ih2
  | cons _ _ ih1 ih2 | mtch _ _ ih1 ih2 =>
      simp only [Syn.rename, RExp.rename, List.map_cons]
      simp [Syn.declares, RExp.declVars, mem_declVars_arm] at hd ih1 ih2
      constructor
      · exact ih1 hS hX (by grind)
      · exact ih2 hS hX (by grind)
  | expr hx _ _ ih1 ih2 =>
      simp only [Syn.declares, mem_declVars_block, RStmt.declVars, not_or] at hd ih1 ih2
      simp only [Syn.rename, RExp.rename, List.map_cons, RStmt.rename] at ih2 ⊢
      exact .expr (scope_rename_left hx hS) (ih1 hS hX hd.1) (ih2 hS hX hd.2)
  | @decl _ _ _ _ _ a b _ _ _ _ hx _ _ ih1 ih2 =>
      simp only [Syn.declares, mem_declVars_block, RStmt.declVars, List.mem_cons, not_or]
        at hd ih1 ih2
      have := ih2 (S := upd S (if a = x then X else a) b)
        (by unfold upd; grind) (by unfold upd; grind) (by grind)
      simp only [Syn.rename, RExp.rename, List.map_cons, RStmt.rename, beq_iff_eq]
        at this ⊢
      have hx := scope_rename_left hx hS
      split <;> simp_all <;> exact .decl (List.forall₂_map_left_iff.mpr hx) (ih1 hS hX) this
  | @arm pat _ _ _ _ _ hs ha h1 _ ih1 ih2 =>
      simp only [Syn.declares, List.mem_cons, exists_eq_or_imp, not_or] at hd ih1 ih2
      simp only [Syn.rename, List.map_cons, RArm.rename]
      have h2 := ih2 hS hX hd.2
      split
      · refine .arm hs ha (h1.mono ?_ (fun _ _ h => h) (fun _ _ h _ _ => h)) h2
        unfold updSame; grind
      · exact .arm hs ha (ih1 (by unfold updSame; grind) (by unfold updSame; grind) hd.1.2) h2

/-- Renaming only adds the new name to the declared variables. -/
theorem Alpha.declares_rename {V : Val → Val → Prop} {C : CId → CId → Prop} {R s t}
    (h : Alpha V C R s t) {x X y : LVar} (hy : (s.rename x X).declares y)
    : s.declares y ∨ y = X := by
  induction h with
  | v | get | panic | cont | nil | noArms | x =>
      simp only [Syn.rename, RExp.rename, List.map_nil] at hy
      try split at hy
      all_goals simp [Syn.declares, RExp.declVars] at hy
  | not _ ih | refS _ ih | refM _ ih | ret _ ih | loop _ ih | brk _ ih | enumerate _ ih
  | tplField _ ih | arr _ ih | tuple _ ih | call _ ih =>
      simp only [Syn.rename, RExp.rename,
        List.attach_map_val (f := (RExp.rename · x X))] at hy ih
      simp only [Syn.declares, RExp.declVars] at hy ih ⊢
      simpa using ih (by simpa using hy)
  | block _ _ ih =>
      simp only [Syn.rename, RExp.rename, List.map_nil] at hy ih
      simp only [Syn.declares, RExp.declVars] at hy ih ⊢
      simpa using ih (by simpa using hy)
  | ife _ _ _ ih1 ih2 ih3 =>
      simp only [Syn.rename, RExp.rename] at hy ih1 ih2 ih3
      simp only [Syn.declares, RExp.declVars, List.mem_append] at hy ih1 ih2 ih3 ⊢
      grind
  | op _ _ ih1 ih2 | assign _ _ ih1 ih2 | index _ _ ih1 ih2 | lframe _ _ ih1 ih2
  | cons _ _ ih1 ih2 | mtch _ _ ih1 ih2 =>
      simp only [Syn.rename, RExp.rename, List.map_cons] at hy ih1 ih2
      simp [Syn.declares, RExp.declVars, mem_declVars_arm] at hy ih1 ih2 ⊢
      grind
  | expr _ _ _ ih1 ih2 =>
      simp only [Syn.rename, RExp.rename, List.map_cons, RStmt.rename, Syn.declares,
        mem_declVars_block, RStmt.declVars] at hy ih1 ih2 ⊢
      grind
  | decl _ _ _ ih1 ih2 =>
      simp only [Syn.rename, RExp.rename, List.map_cons, RStmt.rename, beq_iff_eq]
        at hy ih1 ih2
      split at hy <;>
        simp only [Syn.declares, mem_declVars_block, RStmt.declVars, List.mem_cons]
          at hy ih1 ih2 ⊢ <;> grind
  | arm _ _ _ _ ih1 ih2 =>
      simp only [Syn.rename, List.map_cons, RArm.rename, Syn.declares, List.mem_cons,
        exists_eq_or_imp] at hy ih1 ih2 ⊢
      split at hy <;> grind

/-- What `renameAll` does to a free variable. -/
def renVar (l : List (LVar × LVar)) (u : LVar) : LVar :=
  l.foldl (fun u xy => if u = xy.1 then xy.2 else u) u

/-- `Alpha.rename_left` for all renamings of `renameAll`, to fresh and distinct names. -/
theorem Alpha.renameAll_left {V : Val → Val → Prop} {C : CId → CId → Prop} {R e t}
    (h : Alpha V C R (.e e) t) (l : List (LVar × LVar)) {S : LVar → LVar → Prop}
    (hS : ∀ u v, R u v → S (renVar l u) v)
    (hR : ∀ X ∈ l.map Prod.snd, (∀ u v, R u v → u ≠ X) ∧ X ∉ e.declVars)
    (hn : (l.map Prod.snd).Nodup)
    : Alpha V C S (.e (e.renameAll l)) t := by
  induction l generalizing R e with
  | nil => exact h.mono hS (fun _ _ h => h) (fun _ _ h _ _ => h)
  | cons xy l ih =>
      obtain ⟨x, X⟩ := xy
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp, List.nodup_cons] at hR hn
      have h1 := h.rename_left x X
        (S := fun w v => ∃ u, R u v ∧ w = if u = x then X else u)
        (fun u v huv => ⟨u, huv, rfl⟩)
        (fun v hv => absurd rfl (hR.1.1 X v hv)) hR.1.2
      refine ih h1 ?_ (fun Y hY => ⟨?_, fun hd => ?_⟩) hn.2
      · rintro _ v ⟨u, huv, rfl⟩
        exact hS u v huv
      · rintro _ v ⟨u, huv, rfl⟩ rfl
        split at hY
        · exact hn.1 hY
        · exact (hR.2 _ hY).1 u v huv rfl
      · rcases h.declares_rename hd with hd | rfl
        · exact (hR.2 _ hY).2 hd
        · exact hn.1 hY

/-! ### Source expressions -/

/-- An expression with bound variables and without references is equal to itself up to names. -/
theorem Alpha.of_source {V : Val → Val → Prop} {C : CId → CId → Prop}
    (hV : ∀ v, v.hasRef = false → V v v) (e : RExp) (bs : List RVar) (h : e.varsBound bs)
    (hs : e.isSource) (R : LVar → LVar → Prop) (hR : ∀ x ∈ bs, R x x)
    : Alpha V C R (.e e) (.e e) := by
  have hes
      : ∀ (es : List RExp) (R : LVar → LVar → Prop),
          (∀ e ∈ es, Alpha V C R (.e e) (.e e)) → Alpha V C R (.es es) (.es es) := by
    intro es R h
    induction es with
    | nil => exact .nil
    | cons e es ih => simp at h; exact .cons h.1 (ih h.2)
  have harms
      : ∀ (as : List RArm) (R : LVar → LVar → Prop),
          (∀ a ∈ as,
            a.pat.isSource
            ∧ a.pat.altsAgree
            ∧ Alpha V C (updSame R a.pat.vars) (.e a.body) (.e a.body))
          → Alpha V C R (.arms as) (.arms as) := by
    intro as R h
    induction as with
    | nil => exact .noArms
    | cons a as ih =>
        simp at h; obtain ⟨p, e⟩ := a; exact .arm h.1.1 h.1.2.1 h.1.2.2 (ih h.2)
  fun_induction RExp.varsBound e bs generalizing R
  all_goals simp only [RExp.isSource, Bool.and_eq_true, Bool.not_eq_true',
              List.all_eq_true, List.mem_attach, forall_const, Subtype.forall,
              decide_eq_true_eq]
              at h hs
  case case1 => exact .v (hV _ hs)
  case case2 => exact absurd hs (by simp)
  case case3 => exact .panic
  case case4 => exact .cont
  case case5 => exact .x (hR _ h)
  case case18 ih1 ih2 ih3 =>
    exact .ife (ih1 h.1.1 hs.1.1 R hR) (ih2 h.1.2 hs.1.2 R hR) (ih3 h.2 hs.2 R hR)
  case case19 ih => exact .arr (hes _ _ fun e he => ih e he (h e he) (hs e he) R hR)
  case case20 ih => exact .tuple (hes _ _ fun e he => ih e he (h e he) (hs e he) R hR)
  case case21 ih => exact .call (hes _ _ fun e he => ih e he (h e he) (hs e he) R hR)
  case case22 ih =>
    obtain rfl := List.isEmpty_iff.mp hs.1
    exact .block .nil (ih h hs.2 R hR)
  case case24 ih1 ih2 =>
    obtain rfl := List.isEmpty_iff.mp hs.1.1
    exact .expr .nil (ih1 h.1 hs.1.2 R hR) (ih2 h.2 hs.2 R hR)
  case case23 ih1 ih2 =>
    obtain rfl := List.isEmpty_iff.mp hs.1.1
    refine .decl .nil (ih1 h.1 hs.1.2 R hR) (ih2 h.2 hs.2 _ fun x hx => ?_)
    unfold upd; grind
  case case25 ih1 ih2 =>
    refine .mtch (ih1 h.1 hs.1 R hR) (harms _ _ fun ⟨p, b⟩ ha => ?_)
    have h' := h.2 _ ha
    have hs' := hs.2 _ ha
    simp only [Bool.and_eq_true] at h' hs'
    refine ⟨hs'.1, h'.1, ih2 p b ha h'.2 hs'.2 _ fun x hx => ?_⟩
    unfold updSame; grind
  all_goals first
    | (rename_i ih; constructor; exact ih h hs R hR)
    | (rename_i ih1 ih2; constructor; exact ih1 h.1 hs.1 R hR; exact ih2 h.2 hs.2 R hR)
