import RustLAGC.Compose.Lemmas

/-!
  Lemma 3.23: the determinism of the semantics.

  - (53) is `Tr_unique`. Its existence half is proven, its uniqueness half is `sorry`.
  - (54) is `Tr_finite_or_infinite`. As in the paper it is a consequence of (53), which it takes as a
    hypothesis; it contains no `sorry`.
  - (55) is `Tr_dom_eq`, which is `sorry`.

  The section `Counterexamples` proves that (53) needs its hypotheses on `e`, and that
  (55) does not hold as stated.
-/

open SymTrace

/-! ### Finite and infinite traces -/

/-- A finite or infinite trace: `t i` is its `i`-th element, or `none` past its end. -/
abbrev LimTrace := Nat → Option _root_.TraceElem

namespace LimTrace

def ofList (sh : SymTrace) : LimTrace := fun i => sh[i]?

def Finite (t : LimTrace) : Prop := ∃ sh, t = ofList sh

end LimTrace

/-- `t` is the limit of the traces `r 0, r 1, …`: every position is eventually constant. -/
def IsLim (r : Nat → SymTrace) (t : LimTrace) : Prop := ∀ i, ∃ N, ∀ n ≥ N, (r n)[i]? = t i

/--
  Def. 3.13 with both cases: the traces of all maximal runs, finite or infinite.

  As in the paper, the trace of an infinite run can be finite: it is `⟨σ⟩` for `loop { () }`
  (Example 3.18).
-/
def TrLim (P : RProg) (e : RExp) (σ : SymState) : Set LimTrace :=
  {t |
    (∃ sh ∈ Tr P e σ, t = .ofList sh) ∨ ∃ r, InfRun P e σ r ∧ IsLim (fun n => (r n).sh) t
  }

/-! ### Trace equality modulo renaming (Def. 3.22) for `LimTrace` -/

/-- One element of Def. 3.22, for a fixed renaming `κ` of the call identifiers. -/
def TraceElem.eqModR (κ : CId → CId) (xs : List LVar)
    : _root_.TraceElem → _root_.TraceElem → Prop
  | .state σ1, .state σ2 => σ1.eqModR σ2 xs
  | .event σ11 ev1 σ12, .event σ21 ev2 σ22 =>
      ev1.eqModR ev2 xs κ ∧ σ11.eqModR σ21 xs ∧ σ12.eqModR σ22 xs
  | _, _ => False

def LimTrace.eqModRWith (κ : CId → CId) (t1 t2 : LimTrace) (xs : List LVar) : Prop :=
  ∀ i, Option.Rel (TraceElem.eqModR κ xs) (t1 i) (t2 i)

/--
  Def. 3.22 for finite and infinite traces: all prefixes are equal modulo renaming.

  A single renaming for the whole trace is too strict for an infinite one: a run with infinitely many
  calls may use the call identifiers 0, 1, 2, … or 1, 2, 3, …, which no bijection relates.
-/
def LimTrace.eqModR (t1 t2 : LimTrace) (xs : List LVar) : Prop :=
  ∀ n, ∃ r : Renaming,
    r.bijective ∧ ∀ i < n, Option.Rel (TraceElem.eqModR r.call xs) (t1 i) (t2 i)

/-- On finite traces, `LimTrace.eqModR` is `SymTrace.eqModR`. -/
theorem LimTrace.eqModR_ofList (sh1 sh2 : SymTrace) (h1 : sh1.isConcrete)
    (h2 : sh2.isConcrete) (xs : List LVar)
    : (ofList sh1).eqModR (ofList sh2) xs ↔ SymTrace.eqModR sh1 sh2 h1 h2 xs := by
  have prefixes : (ofList sh1).eqModR (ofList sh2) xs
      ↔ ∃ r : Renaming, r.bijective ∧ (ofList sh1).eqModRWith r.call (ofList sh2) xs := by
    refine ⟨fun h => ?_, fun ⟨r, hr, h⟩ n => ⟨r, hr, fun i _ => h i⟩⟩
    obtain ⟨r, hr, h⟩ := h (sh1.length + 1)
    refine ⟨r, hr, fun i => ?_⟩
    by_cases hi : i < sh1.length + 1
    · exact h i hi
    · have hl := h sh1.length (by omega)
      simp only [ofList] at hl ⊢
      rw [List.getElem?_eq_none (l := sh1) le_rfl] at hl
      have hl : sh2.length ≤ sh1.length := by
        cases h2 : sh2[sh1.length]? with
        | none => exact List.getElem?_eq_none_iff.mp h2
        | some b => rw [h2] at hl; cases hl
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      exact .none
  rw [prefixes]
  clear prefixes
  refine exists_congr fun r => and_congr_right fun _ => ?_
  generalize r.call = κ
  have nil_cons : ∀ b t, ¬ (ofList []).eqModRWith κ (ofList (b :: t)) xs := fun b t h => by
    have h : Option.Rel _ none (some b) := h 0
    cases h
  have cons_nil : ∀ a s, ¬ (ofList (a :: s)).eqModRWith κ (ofList []) xs := fun a s h => by
    have h : Option.Rel _ (some a) none := h 0
    cases h
  have cons_cons : ∀ a s b t, (ofList (a :: s)).eqModRWith κ (ofList (b :: t)) xs
      ↔ TraceElem.eqModR κ xs a b ∧ (ofList s).eqModRWith κ (ofList t) xs := fun a s b t => by
    constructor
    · intro h
      have h0 : Option.Rel _ (some a) (some b) := h 0
      exact ⟨by cases h0 with | some h => exact h, fun i => h (i + 1)⟩
    · rintro ⟨h, h'⟩ (_ | i)
      · exact Option.Rel.some h
      · exact h' i
  induction sh1 generalizing sh2 with
  | nil =>
      cases sh2 with
      | nil =>
          exact iff_of_true (fun _ => Option.Rel.none)
            (by simp only [SymTrace.eqModRWith])
      | cons b t =>
          exact iff_of_false (nil_cons b t)
            (by simp only [SymTrace.eqModRWith, not_false_eq_true])
  | cons a s ih =>
      cases sh2 with
      | nil =>
          refine iff_of_false (cons_nil a s) ?_
          cases a <;> simp only [SymTrace.eqModRWith, not_false_eq_true]
      | cons b t =>
          refine (cons_cons a s b t).trans
            ((and_congr_right fun _ => ih t (isConcrete_cons _ _ h1) (isConcrete_cons _ _ h2)).trans ?_)
          cases a <;> cases b <;> conv_rhs => unfold SymTrace.eqModRWith
          all_goals simp only [TraceElem.eqModR, and_assoc, false_and]

/-! `LimTrace.eqModR` is an equivalence relation (Prop. 3.21 for traces). -/

theorem LimTrace.eqModR.refl (t : LimTrace) (xs : List LVar) : t.eqModR t xs := by
  refine fun _ => ⟨.id, by simp, fun i _ => ?_⟩
  cases t i with
  | none => exact .none
  | some a =>
      refine .some ?_
      cases a with
      | state σ => exact .refl σ xs
      | event σ1 ev σ2 => exact ⟨.refl ev xs, .refl σ1 xs, .refl σ2 xs⟩

theorem LimTrace.eqModR.symm {t1 t2 : LimTrace} {xs : List LVar} (h : t1.eqModR t2 xs)
    : t2.eqModR t1 xs := by
  intro n
  obtain ⟨r, hr, h⟩ := h n
  refine ⟨r.inv, r.inv_bij hr, fun i hi => ?_⟩
  have h := h i hi
  revert h
  generalize t1 i = a, t2 i = b
  rintro (h | _)
  · rename_i a b
    refine .some ?_
    cases a <;> cases b
    · exact SymState.eqModR.symm _ _ _ h
    · exact h.elim
    · exact h.elim
    · exact ⟨h.1.symm hr, SymState.eqModR.symm _ _ _ h.2.1, SymState.eqModR.symm _ _ _ h.2.2⟩
  · exact .none

theorem LimTrace.eqModR.trans {t1 t2 t3 : LimTrace} {xs : List LVar}
    (h1 : t1.eqModR t2 xs) (h2 : t2.eqModR t3 xs)
    : t1.eqModR t3 xs := by
  intro n
  obtain ⟨r1, hr1, h1⟩ := h1 n
  obtain ⟨r2, hr2, h2⟩ := h2 n
  refine ⟨r1.compose r2, Renaming.compose_bij r1 r2 hr1 hr2, fun i hi => ?_⟩
  have h1 := h1 i hi
  have h2 := h2 i hi
  revert h1 h2
  generalize t1 i = a, t2 i = b, t3 i = c
  rintro (h1 | _) h2
  · rename_i a b
    cases h2 with
    | some h2 =>
        rename_i c
        refine .some ?_
        cases a <;> cases b <;> cases c <;> first
          | exact h1.elim
          | exact h2.elim
          | exact SymState.eqModR_trans _ _ _ _ ⟨h1, h2⟩
          | exact ⟨h1.1.trans h2.1, SymState.eqModR_trans _ _ _ _ ⟨h1.2.1, h2.2.1⟩,
              SymState.eqModR_trans _ _ _ _ ⟨h1.2.2, h2.2.2⟩⟩
  · cases h2; exact .none

/-- Equal traces have the same length, so either both are finite or none is. -/
theorem LimTrace.eqModR.finite {t1 t2 : LimTrace} {xs : List LVar} (h : t1.eqModR t2 xs)
    (hf : t1.Finite)
    : t2.Finite := by
  obtain ⟨sh, rfl⟩ := hf
  refine ⟨(List.range sh.length).map fun i => (t2 i).getD default, ?_⟩
  funext i
  obtain ⟨_, _, h⟩ := h (i + 1)
  have := h i (by omega)
  simp only [ofList] at this ⊢
  by_cases hi : i < sh.length
  · rw [List.getElem?_eq_getElem hi] at this
    cases ht : t2 i with
    | none => rw [ht] at this; cases this
    | some b => simp [hi, ht]
  · rw [List.getElem?_eq_none (by omega)] at this
    cases ht : t2 i with
    | none => simp [hi]
    | some b => rw [ht] at this; cases this

/-! ### Every run has a trace -/

/-- `chop` keeps every position, except that it may turn the last state into an event. -/
private def rank : Option _root_.TraceElem → Nat
  | none => 0
  | some (.state _) => 1
  | some (.event ..) => 2

private theorem chop_rank {a b sh : SymTrace} (h : chop a b = some sh) (i : Nat)
    : sh[i]? = a[i]? ∨ rank a[i]? < rank sh[i]? := by
  have app : ∀ c : SymTrace, (a ++ c)[i]? = a[i]? ∨ rank a[i]? < rank (a ++ c)[i]? := by
    intro c
    by_cases hi : i < a.length
    · exact .inl (List.getElem?_append_left hi)
    · rw [List.getElem?_eq_none (l := a) (by omega)]
      cases (a ++ c)[i]? with
      | none => exact .inl rfl
      | some x => cases x <;> simp [rank]
  unfold chop at h
  split at h
  · split at h <;> cases h; exact app _
  · split at h <;> cases h; exact app _
  · rename_i hg
    split at h <;> cases h
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hg
    rw [List.dropLast_concat]
    rcases Nat.lt_trichotomy i ys.length with hi | rfl | hi
    · left; rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
    · right; simp [rank]
    · rw [List.getElem?_eq_none (l := ys ++ [_])
        (by simp only [List.length_append, List.length_singleton]; omega)]
      generalize (ys ++ _ : SymTrace)[i]? = o
      cases o with
      | none => exact .inl rfl
      | some x => cases x <;> simp [rank]
  · split at h <;> cases h; exact app _
  · cases h

private theorem Step.rank {P : RProg} {c d : Config} (h : Step P c d) (i : Nat)
    : d.sh[i]? = c.sh[i]? ∨ _root_.rank c.sh[i]? < _root_.rank d.sh[i]? := by
  cases h <;> (rename_i h; obtain ⟨_, _, _, _, h, _⟩ := h; exact chop_rank h i)

/-- The limit in Def. 3.13 exists. -/
theorem InfRun.exists_lim {P : RProg} {e : RExp} {σ : SymState} {r : Nat → Config}
    (h : InfRun P e σ r)
    : ∃ t, IsLim (fun n => (r n).sh) t := by
  suffices ∀ i, ∃ N, ∀ n ≥ N, (r n).sh[i]? = (r N).sh[i]? by
    choose N hN using this
    exact ⟨fun i => (r (N i)).sh[i]?, fun i => ⟨N i, hN i⟩⟩
  intro i
  -- the rank of position `i` only grows and is at most 2
  have key
      : ∀ k N, 2 - rank (r N).sh[i]? ≤ k → ∃ N, ∀ n ≥ N, (r n).sh[i]? = (r N).sh[i]? := by
    intro k
    induction k with
    | zero =>
        intro N hk
        refine ⟨N, fun n hn => ?_⟩
        induction n, hn using Nat.le_induction with
        | base => rfl
        | succ n _ ih =>
            rcases (h.2 n).rank i with h' | h'
            · exact h'.trans ih
            · rw [ih] at h'
              have : ∀ x, rank x ≤ 2 := by intro x; unfold rank; split <;> omega
              have := this (r (n + 1)).sh[i]?
              omega
    | succ k ih =>
        intro N hk
        by_cases hc : ∀ n ≥ N, (r n).sh[i]? = (r N).sh[i]?
        · exact ⟨N, hc⟩
        · have : ∃ n ≥ N, rank (r N).sh[i]? < rank (r n).sh[i]? := by
            by_contra hno
            push Not at hno
            refine hc fun n hn => ?_
            induction n, hn using Nat.le_induction with
            | base => rfl
            | succ n hn ih =>
                rcases (h.2 n).rank i with h' | h'
                · exact h'.trans ih
                · rw [ih] at h'; have := hno (n + 1) (by omega); omega
          obtain ⟨n, _, hr⟩ := this
          exact ih n (by omega)
  exact key 2 0 (by omega)

/-- Every expression has a maximal run, and hence a trace. -/
theorem TrLim_nonempty (P : RProg) (e : RExp) (σ : SymState) : ∃ t, t ∈ TrLim P e σ := by
  by_cases h : ∃ c, Steps P (.init σ e) c ∧ Final P c
  · obtain ⟨⟨sh, k⟩, hs, hf⟩ := h
    exact ⟨_, .inl ⟨sh, ⟨k, hs, hf⟩, rfl⟩⟩
  · have next : ∀ c : {c // Steps P (.init σ e) c}, ∃ d : {c // Steps P (.init σ e) c},
        Step P c.1 d.1 := by
      rintro ⟨c, hc⟩
      have : ¬ Final P c := fun hf => h ⟨c, hc, hf⟩
      simp only [Final, not_forall, not_not] at this
      obtain ⟨d, hd⟩ := this
      exact ⟨⟨d, hc.tail hd⟩, hd⟩
    choose f hf using next
    let r : Nat → {c // Steps P (.init σ e) c} := fun n => Nat.rec ⟨_, .refl⟩ (fun _ => f) n
    have hr : InfRun P e σ (fun n => (r n).1) := ⟨rfl, fun n => hf (r n)⟩
    obtain ⟨t, ht⟩ := hr.exists_lim
    exact ⟨t, .inr ⟨_, hr, ht⟩⟩

/-! ### Lemma 3.23 -/

/-- `|Tr(e, σ)/≃_dom(σ)| = 1`: there is a trace, and any two traces are equal modulo renaming. -/
def TrUnique (P : RProg) (e : RExp) (σ : SymState) : Prop :=
  (∃ t, t ∈ TrLim P e σ) ∧ ∀ t1 ∈ TrLim P e σ, ∀ t2 ∈ TrLim P e σ, t1.eqModR t2 σ.dom

/--
  Lemma 3.23, (53).

  `P.wf` ensures that all variables in the functions of `P` are bound, and that they contain no
  reference values. As `e` is an arbitrary expression and not a part of `P`, it has to satisfy both as
  well, with its variables bound in `σ`: see `not_Tr_unique` and `not_Tr_unique_ref`. For a whole
  program `P.wf` is enough, see `RProg.Tr_unique`. A dangling reference in `σ` would refer to the name
  that rule (38) may pick, see `not_Tr_unique_dangling`.

  Not provable yet: rule (14) must not pick the borrow identifier of a reference that is only in the
  expression or on the stack, see `not_Tr_unique_borrow`.
-/
theorem Tr_unique (P : RProg) (e : RExp) (σ : SymState) (hP : P.wf)
    (he : e.varsBound σ.dom) (hs : e.isSource) (hσ : σ.refsBound)
    : TrUnique P e σ := by
  refine ⟨TrLim_nonempty P e σ, ?_⟩
  sorry

/-- (53) for the traces `Tr(P)` of a well-formed program. -/
theorem RProg.Tr_unique (P : RProg) (hP : P.wf)
    : TrUnique P (.call P.main.iden []) SymState.empty :=
  _root_.Tr_unique P _ _ hP (by simp [RExp.varsBound])
    (by simp [RExp.isSource]) (by simp)

/--
  Lemma 3.23, (54), as a consequence of (53).

  (53) is a hypothesis instead of a use of `Tr_unique`, so that this proof does not depend on `sorry`.
-/
theorem Tr_finite_or_infinite {P : RProg} {e : RExp} {σ : SymState} (h : TrUnique P e σ)
    : (∀ t ∈ TrLim P e σ, t.Finite) ∨ (∀ t ∈ TrLim P e σ, ¬ t.Finite) := by
  by_cases hf : ∃ t ∈ TrLim P e σ, t.Finite
  · obtain ⟨t, ht, hf⟩ := hf
    exact .inl fun t' ht' => (h.2 t ht t' ht').finite hf
  · exact .inr fun t ht hf' => hf ⟨t, ht, hf'⟩

/--
  Lemma 3.23, (55).

  Not provable yet: rule (40) must drop the variables of a block. That is not enough for calls and
  panics, see `not_Tr_dom_eq_call` and `not_Tr_dom_eq_panic`.
-/
theorem Tr_dom_eq (P : RProg) (e : RExp) (σ : SymState) (sh : SymTrace)
    (h : .ofList sh ∈ TrLim P e σ)
    : ∃ σ', sh.last? = some σ' ∧ ∀ x, x ∈ σ.dom ↔ x ∈ σ'.dom := by
  sorry

/-! ### Counterexamples for the current rules -/

section Counterexamples

private abbrev σ0 := SymState.empty
private abbrev tt : SVal := .val (.b true)

private theorem mem_eval_self {σ : SymState} {e : RExp} {c : ContTr}
    (hn : nextExp e RExp.isValue = (e, id)) (h : c ∈ evalBase σ e)
    : c ∈ eval σ e := by
  rwa [eval_of_nextExp_self σ e id hn]

private abbrev u1 := σ0.insert "a" tt
private abbrev P0 : RProg := .prog [] (.func "main" [] .unit)

/-! #### (53): free variables -/

/-- `{ let x = true; return y }` -/
private abbrev eFree : RExp := .block [.decl "x" (.v (.b true))] (.ret (.x "y"))

private theorem free_mem (X : LVar) (b : Bool)
    (h : X = "a" ∧ b = false ∨ X = "y" ∧ b = true)
    : .ofList [.state σ0, .event (σ0.insert X tt) (.retEv (.b b)) (σ0.insert X tt)]
      ∈ TrLim P0 eFree σ0 := by
  refine .inl ⟨_, ⟨[⟨.block [] .unit⟩], stepN_steps (n := 3) ?_, ?_⟩, rfl⟩
  · refine ⟨⟨[.state σ0, .state (σ0.insert X tt)], [⟨.block [] (.ret (.x "y"))⟩]⟩,
        .update (σ := σ0) (by decide) rfl (by decide) ?_ ?_,
      ⟨_, [⟨.block [] (.ret (.v (.b b)))⟩]⟩, .silent (σ := σ0.insert X tt) ?_ rfl rfl ?_,
      _, .eval (σ := σ0.insert X tt) rfl rfl
        ⟨[.event (σ0.insert X tt) (.retEv (.b b)) (σ0.insert X tt)], .empty, ?_, ?_, ?_, ?_⟩, rfl⟩
    · refine mem_eval_self (by simp [nextExp]) ?_
      simp only [evalBase]
      exact ⟨X, ⟨by simp, by simp [RExp.declVars]⟩, by simp [RExp.rename]⟩
    all_goals rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | decide
      | rfl
      | (rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]; done)
      | (rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]; rfl)
  · intro d hd
    cases hd with
    | eval _ hr _ => cases hr
    | call _ _ h => obtain ⟨_, _, _, h⟩ := h.invoked; cases h

/--
  (53) is false for `{ let x = true; return y }` in the empty state: `y` is neither in the state nor
  declared, so rule (38) can rename `x` to `y`. The program itself is well-formed, so `P.wf` does not
  replace the hypothesis `e.varsBound σ.dom` in `Tr_unique`.
-/
theorem not_Tr_unique
    : ¬ ∀ (P : RProg) (e : RExp) (σ : SymState), P.wf → TrUnique P e σ := by
  intro h
  have hP : P0.wf := by simp [RExp.unit, RExp.varsBound, RExp.isSource]
  obtain ⟨_, _, h⟩ := (h P0 eFree σ0 hP).2 _ (free_mem "a" false (.inl ⟨rfl, rfl⟩))
    _ (free_mem "y" true (.inr ⟨rfl, rfl⟩)) 2
  have h : Option.Rel _ (some _) (some _) := h 1 (by omega)
  cases h with
  | some h =>
      obtain ⟨r, _, _, _, h⟩ := h.1
      simp at h

/-! #### Calls -/

private abbrev i0 : CId := ⟨0⟩
private abbrev i1 : CId := ⟨1⟩
private abbrev fnId : RFunc := .func "id" ["n"] (.ret (.x "n"))
private abbrev P1 : RProg := .prog [fnId] (.func "main" [] .unit)
private abbrev σ1 := σ0.insert "X" (.val (.z 3))
private abbrev σ2 := σ1.insert "Y" (.val (.z 3))

private abbrev callTr (i : CId) : SymTrace :=
  [
    .event σ0 (.invEv "id" i [.z 3]) σ0,
    .event σ0 (.invREv "id" i [.val (.z 3)]) σ1,
    .event σ1 (.retEv (.z 3)) σ1,
    .event σ1 (.compREv i (.val (.z 3))) σ2
  ]

/-- `id(3)` for `fn id(n) { return n }`. There is no block and no declaration. -/
private theorem call_mem (i : CId) (hi : i = i0 ∨ i = i1)
    : .ofList (callTr i) ∈ TrLim P1 (.call "id" [.v (.z 3)]) σ0 := by
  have hw : ∀ n ≤ 4, wf ((callTr i).take n) := by
    rcases hi with rfl | rfl <;> decide
  refine .inl ⟨_, ⟨[⟨.v (.z 3)⟩], stepN_steps (n := 6) ?_, final_value ?_⟩, rfl⟩
  · refine ⟨⟨(callTr i).take 1, [⟨.get i⟩]⟩,
        .eval rfl (by decide) ⟨[.event σ0 (.invEv "id" i [.z 3]) σ0], .empty, ?_, rfl, rfl, hw 1 (by omega)⟩,
      ⟨(callTr i).take 2, [⟨.ret (.x "X")⟩, ⟨.get i⟩]⟩,
        .call (foo := fnId) rfl (by simp) ⟨invREvX σ0 "id" i ["X"],
          ⟨[("X", .z 3)].toAssocList, by decide⟩,
          ⟨i, ["X"], by decide, by decide, by decide, by simp [RExp.declVars], by simp [RExp.rename]⟩, rfl, rfl,
          hw 2 (by omega)⟩,
      ⟨(callTr i).take 2, [⟨.ret (.v (.z 3))⟩, ⟨.get i⟩]⟩,
        .silent (hw 2 (by omega)) rfl rfl ?_,
      ⟨(callTr i).take 3, [⟨.unit⟩, ⟨.get i⟩]⟩,
        .eval rfl rfl ⟨[.event σ1 (.retEv (.z 3)) σ1], .empty, ?_, rfl, rfl, hw 3 (by omega)⟩,
      ⟨callTr i, [⟨.x "Y"⟩]⟩,
        .ret rfl rfl ⟨compREvX σ1 i "Y", ⟨[("Y", .z 3)].toAssocList, by decide⟩, ?_, rfl, rfl,
          hw 4 (by omega)⟩,
      _, .silent (hw 4 (by omega)) rfl rfl ?_, rfl⟩
    · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
    · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
    · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
    · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
    · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  · intro _ _ _ h; cases h

-- The call identifier is arbitrary (rule (32)), but it does not matter modulo renaming.
example : (LimTrace.ofList (callTr i0)).eqModR (.ofList (callTr i1)) σ0.dom := by
  let κ : CId → CId := fun i => if i = i0 then i1 else if i = i1 then i0 else i
  have hκ : ∀ i, κ (κ i) = i := by intro i; simp only [κ]; grind
  let r : Renaming := ⟨fun y => y, fun y => y, fun y => y, fun y => y, κ, κ⟩
  have hr : r.bijective := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩, fun _ _ h => h, fun y => ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl, fun x y h => by rw [← hκ x, ← hκ y]; exact congrArg κ h,
    fun y => ⟨κ y, hκ y⟩, hκ⟩
  have hev : ∀ ev : EventMarker, ev.eqModR (ev.rename r) σ0.dom κ := fun ev => ⟨r, hr, rfl, fun _ _ => rfl, rfl⟩
  have el : ∀ (σ : SymState) (ev : EventMarker) (σ' : SymState), TraceElem.eqModR κ σ0.dom (.event σ ev σ') (.event σ (ev.rename r) σ') :=
    fun σ ev σ' => ⟨hev ev, .refl σ _, .refl σ' _⟩
  refine fun _ => ⟨r, hr, fun i _ => ?_⟩
  match i with
  | 0 =>
      exact .some
        (by simpa [r, κ, -SymState.empty] using el σ0 (.invEv "id" i0 [.z 3]) σ0)
  | 1 =>
      exact .some
        (by simpa [r, κ, -SymState.empty] using el σ0 (.invREv "id" i0 [.val (.z 3)]) σ1)
  | 2 => exact .some (by simpa [r, κ, -SymState.empty] using el σ1 (.retEv (.z 3)) σ1)
  | 3 =>
      exact .some
        (by simpa [r, κ, -SymState.empty] using el σ1 (.compREv i0 (.val (.z 3))) σ2)
  | n + 4 => exact .none

/-! #### (53): borrow identifiers -/

private abbrev v0 := (σ0.insert "x" (.val (.z 1))).insert "r" (.val (.tuple []))

private abbrev refTr (b : BId) : SymTrace :=
  [.state v0, .state (v0.insert "r" (.val (.refS (.pV "x") b)))]

private theorem ref_mem (b : BId) (hb : b = ⟨"0"⟩ ∨ b = ⟨"1"⟩)
    : .ofList (refTr b) ∈ TrLim P0 (.assign (.x "r") (.refS (.x "x"))) v0 := by
  have hw : wf (refTr b) := by rcases hb with rfl | rfl <;> decide
  refine .inl ⟨_, ⟨[⟨.unit⟩], stepN_steps (n := 2) ?_, final_value ?_⟩, rfl⟩
  · refine ⟨⟨_, [⟨.assign (.x "r") (.v (.refS (.pV "x") b))⟩]⟩,
        .silent (σ := v0) (by decide) rfl (by decide) ?_,
      _, .update (σ := v0) (by decide) rfl (by decide) ?_ hw, rfl⟩
    · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase, replaceCont]
    · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  · intro _ _ _ h; cases h

-- The borrow identifier is arbitrary (rule (14)), but it does not matter modulo renaming.
example : (LimTrace.ofList (refTr ⟨"0"⟩)).eqModR (.ofList (refTr ⟨"1"⟩)) v0.dom := by
  let β : BId → BId := fun b => if b = ⟨"0"⟩ then ⟨"1"⟩ else if b = ⟨"1"⟩ then ⟨"0"⟩ else b
  have hβ : ∀ b, β (β b) = b := by intro b; simp only [β]; grind
  let r : Renaming := ⟨fun y => y, fun y => y, β, β, fun y => y, fun y => y⟩
  have hr : r.bijective := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩,
    fun x y h => by rw [← hβ x, ← hβ y]; exact congrArg β h, fun y => ⟨β y, hβ y⟩,
    fun _ => rfl, hβ, fun _ _ h => h, fun y => ⟨y, rfl⟩, fun _ => rfl⟩
  refine fun _ => ⟨.id, by simp, fun i _ => ?_⟩
  match i with
  | 0 => exact .some (.refl v0 _)
  | 1 =>
      refine .some ⟨r, hr, fun _ _ => rfl, fun x hx => ⟨hx, ?_⟩, fun x hx => ⟨hx, ?_⟩⟩
      all_goals
        have hx : x = "r" ∨ x = "x" := by simpa using hx
        rcases hx with rfl | rfl <;> simp [r, β, Place.rename]
  | n + 2 => exact .none

/-! #### (53): no capture by a pattern -/

/-- `fn f(n) { return match 5 { y => n } }` -/
private abbrev fnF : RFunc :=
  .func "f" ["n"] (.ret (.mtch (.v (.z 5)) [⟨.pv "y", .x "n"⟩]))

-- Rule (34) cannot rename `n` to `y` ...
example (σ : SymState) (τ : SymTrace) (m : ContMarker) (h : (τ, m) ∈ evalFn σ fnF)
    : ∃ X, X ∉ σ.dom ∧ X ≠ "y" ∧ m = ⟨.ret (.mtch (.v (.z 5)) [⟨.pv "y", .x X⟩])⟩ := by
  obtain ⟨i, Xs, hlen, hdom, -, hfr, h⟩ := h
  obtain ⟨-, rfl⟩ := Prod.mk.inj h
  match Xs, hlen with
  | [X], _ =>
      exact ⟨
        X,
        by simpa [-SymState.dom] using hdom,
        by simpa [RExp.declVars] using (hfr X (by simp)).2,
        by simp [RExp.rename, RArm.rename]
      ⟩

-- ... and rule (31) does not overwrite any variable, so `f(3)` returns the value of `X`, which is 3.
example (σ : SymState) (X : LVar) (hX : X ∈ σ.dom) (τ : SymTrace) (m : ContMarker)
    (h : (τ, m) ∈ eval σ (.ret (.mtch (.v (.z 5)) [⟨.pv "y", .x X⟩]))) (hy : X ≠ "y")
    : m = ⟨.ret (.x X)⟩
      ∧ ∃ Y, Y ≠ X ∧ τ = [.state σ, .state (σ.insert Y (.val (.z 5)))] := by
  rw [eval_eq_nextExp _ _ (by simp)] at h
  simp only [nextExp, RExp.isValue, RExp.asValue, Option.isSome_some, Option.isSome_none,
    ite_true, Bool.false_eq_true, ite_false, evalBase, patMatch, matchArm, replaceCont]
    at h
  obtain ⟨_, ⟨Xs, σ', hlen, hfr, -, hm, rfl⟩, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  match Xs, hlen with
  | [Y], _ =>
      simp [patMatch] at hm
      subst hm
      exact ⟨by simp [RExp.rename, hy], Y, fun h => (hfr Y (by simp)).1 (h ▸ hX), rfl⟩

/-! #### (53): reference values in the expression -/

private abbrev w0 := σ0.insert "x" (.val (.z 1))

/-- `match e { RefS(x, 0) => 1, _ => 2 }` -/
private abbrev refMatch (e : RExp) : RExp :=
  .mtch e [⟨.v (.refS (.pV "x") ⟨"0"⟩), .v (.z 1)⟩, ⟨.wild, .v (.z 2)⟩]

private abbrev refMatchTr (n : Int) : SymTrace :=
  [.state w0, .event w0 (.retEv (.z n)) w0]

private theorem refMatch_final (n : Int) : Final P0 ⟨refMatchTr n, [⟨.unit⟩]⟩ := by
  refine final_value ?_
  intro _ _ _ h; cases h

private theorem refMatch_mem1
    : .ofList (refMatchTr 1) ∈ TrLim P0 (.ret (refMatch (.refS (.x "x")))) w0 := by
  refine .inl ⟨_, ⟨_, stepN_steps (n := 3) ?_, refMatch_final 1⟩, rfl⟩
  refine ⟨
    ⟨[.state w0], [⟨.ret (refMatch (.v (.refS (.pV "x") ⟨"0"⟩)))⟩]⟩,
    .silent (σ := w0) (by decide) rfl rfl ?_,
    ⟨[.state w0, .state w0], [⟨.ret (.v (.z 1))⟩]⟩,
    .update (σ := w0) (by decide) rfl rfl ?_ (by decide),
    _,
    .eval (σ := w0) rfl rfl
      ⟨[.event w0 (.retEv (.z 1)) w0], .empty, ?_, rfl, rfl, by decide⟩,
    rfl
  ⟩
  · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase, replaceCont]
  · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase, matchArm, replaceCont]
  · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]

private theorem refMatch_mem2
    : .ofList (refMatchTr 2) ∈ TrLim P0 (.ret (refMatch (.refS (.x "x")))) w0 := by
  refine .inl ⟨_, ⟨_, stepN_steps (n := 4) ?_, refMatch_final 2⟩, rfl⟩
  refine ⟨
    ⟨[.state w0], [⟨.ret (refMatch (.v (.refS (.pV "x") ⟨"1"⟩)))⟩]⟩,
    .silent (σ := w0) (by decide) rfl rfl ?_,
    ⟨[.state w0], [⟨.ret (.mtch (.v (.refS (.pV "x") ⟨"1"⟩)) [⟨.wild, .v (.z 2)⟩])⟩]⟩,
    .silent (σ := w0) (by decide) rfl rfl ?_,
    ⟨[.state w0, .state w0], [⟨.ret (.v (.z 2))⟩]⟩,
    .update (σ := w0) (by decide) rfl rfl ?_ (by decide),
    _,
    .eval (σ := w0) rfl rfl
      ⟨[.event w0 (.retEv (.z 2)) w0], .empty, ?_, rfl, rfl, by decide⟩,
    rfl
  ⟩
  · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase, replaceCont]
  · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase, replaceCont]
  · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase, matchArm, replaceCont]
  · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]

/--
  (53) is false for `return match &x { RefS(x, 0) => 1, _ => 2 }`, although all variables are bound: the
  result depends on the borrow identifier that rule (14) picks. So `Tr_unique` needs `e.isSource`.
-/
theorem not_Tr_unique_ref
    : ¬ ∀ (P : RProg) (e : RExp) (σ : SymState),
          P.wf → e.varsBound σ.dom → TrUnique P e σ := by
  intro h
  have hP : P0.wf := by simp [RExp.unit, RExp.varsBound, RExp.isSource]
  obtain ⟨_, _, h⟩ := (h P0 _ w0 hP (by simp [RExp.varsBound])).2 _ refMatch_mem1 _ refMatch_mem2 2
  have h : Option.Rel _ (some _) (some _) := h 1 (by omega)
  cases h with
  | some h =>
      obtain ⟨r, _, _, _, h⟩ := h.1
      simp at h

/-! #### (53): borrow identifiers of references that are not yet in the state -/

/-- `fn f(a, b) { return 1 }` -/
private abbrev fnTwo : RFunc := .func "f" ["a", "b"] (.ret (.v (.z 1)))
private abbrev P3 : RProg := .prog [fnTwo] (.func "main" [] .unit)
private abbrev rf (b : String) : Val := .refS (.pV "x") ⟨b⟩
private abbrev r1 (b : String) := (w0.insert "c" (.val (rf "0"))).insert "d" (.val (rf b))
private abbrev twoTr (b : String) : SymTrace :=
  [
    .event w0 (.invEv "f" i0 [rf "0", rf b]) w0,
    .event w0 (.invREv "f" i0 [.val (rf "0"), .val (rf b)]) (r1 b),
    .event (r1 b) (.retEv (.z 1)) (r1 b),
    .event (r1 b) (.compREv i0 (.val (.z 1))) ((r1 b).insert "e" (.val (.z 1)))
  ]

private theorem two_mem (b : String) (h : b = "0" ∨ b = "1")
    : .ofList (twoTr b) ∈ TrLim P3 (.call "f" [.refS (.x "x"), .refS (.x "x")]) w0 := by
  have hw : ∀ n ≤ 4, wf ((twoTr b).take n) := by rcases h with rfl | rfl <;> decide
  refine .inl ⟨_, ⟨[⟨.v (.z 1)⟩], stepN_steps (n := 7) ?_, final_value ?_⟩, rfl⟩
  · refine ⟨
      ⟨[.state w0], [⟨.call "f" [.v (rf "0"), .refS (.x "x")]⟩]⟩,
      .silent (σ := w0) (by decide) rfl rfl ?_,
      ⟨[.state w0], [⟨.call "f" [.v (rf "0"), .v (rf b)]⟩]⟩,
      .silent (σ := w0) (by decide) rfl rfl ?_,
      ⟨(twoTr b).take 1, [⟨.get i0⟩]⟩,
      .eval (σ := w0) rfl rfl
        ⟨[.event w0 (.invEv "f" i0 [rf "0", rf b]) w0], .empty, ?_, rfl, rfl, hw 1 (by omega)⟩,
      ⟨(twoTr b).take 2, [⟨.ret (.v (.z 1))⟩, ⟨.get i0⟩]⟩,
      .call (σ := w0) (foo := fnTwo) rfl (by simp) ⟨invREvX w0 "f" i0 ["c", "d"],
        ⟨[("c", rf "0"), ("d", rf b)].toAssocList, by simp⟩,
        ⟨i0, ["c", "d"], by simp, by simp, by simp, by simp [RExp.declVars],
          by simp [RExp.rename]⟩, ?_, ?_, hw 2 (by omega)⟩,
      ⟨(twoTr b).take 3, [⟨.unit⟩, ⟨.get i0⟩]⟩,
      .eval (σ := r1 b) rfl rfl
        ⟨[.event (r1 b) (.retEv (.z 1)) (r1 b)], .empty, ?_, ?_, ?_, hw 3 (by omega)⟩,
      ⟨twoTr b, [⟨.x "e"⟩]⟩,
      .ret (σ := r1 b) rfl rfl
        ⟨compREvX (r1 b) i0 "e", ⟨[("e", .z 1)].toAssocList, by simp⟩, ?_, ?_, ?_, hw 4 (by omega)⟩,
      _,
      .silent (σ := (r1 b).insert "e" (.val (.z 1))) (hw 4 (by omega)) rfl rfl ?_,
      rfl
    ⟩
    all_goals rcases h with rfl | rfl
    all_goals first
      | rfl
      | (rw [eval_eq_nextExp _ _ (by simp)]
         simp [nextExp, splitExprList, evalBase, replaceCont])
  · intro _ _ _ h; cases h

/--
  (53) is false for `f(&x, &x)`, although all hypotheses of `Tr_unique` hold. Rule (14) only requires
  that the borrow identifier is not in the state. The first reference is only in the expression when the
  second one is evaluated, so both can get the same identifier or different ones. The paper excludes
  this: "two references created by different expressions are distinct".
-/
theorem not_Tr_unique_borrow
    : ¬ ∀ (P : RProg) (e : RExp) (σ : SymState),
          P.wf → e.varsBound σ.dom → e.isSource → σ.refsBound → TrUnique P e σ := by
  intro h
  have hP : P3.wf := by simp [RExp.unit, RExp.varsBound, RExp.isSource]
  obtain ⟨_, _, h⟩ := (h P3 _ w0 hP (by simp [RExp.varsBound]) (by simp [RExp.isSource])
    (by simp)).2 _ (two_mem "0" (.inl rfl)) _ (two_mem "1" (.inr rfl)) 1
  have h : Option.Rel _ (some _) (some _) := h 0 (by omega)
  cases h with
  | some h =>
      obtain ⟨r, _, _, _, h⟩ := h.1
      simp at h
      have := h.2.1.2.trans h.2.2.2.symm
      exact absurd this (by decide)

/-! #### (53): dangling references in the initial state -/

private abbrev d0 := σ0.insert "r" (.val (.refS (.pV "a") ⟨"0"⟩))
private theorem dang_mem (X : LVar) (hX : X = "a" ∨ X = "c")
    : .ofList [.state d0, .state (d0.insert X tt)]
      ∈ TrLim P0 (.block [.decl "x" (.v (.b true))] .unit) d0 := by
  have hw : wf [.state d0, .state (d0.insert X tt)] := by rcases hX with rfl | rfl <;> decide
  refine .inl ⟨_, ⟨[⟨.unit⟩], stepN_steps (n := 2) ?_, final_value ?_⟩, rfl⟩
  · refine ⟨⟨_, [⟨.block [] .unit⟩]⟩, .update (σ := d0) (by decide) rfl rfl ?_ hw,
      _, .silent (σ := d0.insert X tt) hw rfl rfl ?_, rfl⟩
    · refine mem_eval_self (by simp [nextExp]) ?_
      simp only [evalBase]
      exact ⟨X, ⟨by rcases hX with rfl | rfl <;> decide, by simp [RExp.declVars, RExp.unit]⟩,
        by simp [RExp.rename, RExp.unit]⟩
    · rw [eval_eq_nextExp _ _ (by simp [RExp.unit])]; simp [nextExp, evalBase, RExp.unit]
  · intro _ _ _ h; cases h

/--
  (53) is false for `{ let x = true; () }` if the state contains a reference to a variable `a` that is
  not in the state: rule (38) can rename `x` to `a`, and the reference then refers to `x`.
-/
theorem not_Tr_unique_dangling
    : ¬ ∀ (P : RProg) (e : RExp) (σ : SymState),
          P.wf → e.varsBound σ.dom → e.isSource → TrUnique P e σ := by
  intro h
  have hP : P0.wf := by simp [RExp.unit, RExp.varsBound, RExp.isSource]
  obtain ⟨_, _, h⟩ := (h P0 _ d0 hP (by simp [RExp.varsBound, RExp.unit])
    (by simp [RExp.isSource, RExp.unit])).2 _ (dang_mem "a" (.inl rfl)) _ (dang_mem "c" (.inr rfl)) 2
  have h : Option.Rel _ (some _) (some _) := h 1 (by omega)
  cases h with
  | some h =>
      obtain ⟨r, hr, hx, h, _⟩ := h
      have hrr : r.var "r" = "r" := hx "r" (by decide)
      have h1 := (h "r" (by decide)).2
      rw [hrr] at h1
      simp at h1
      have h1 : r.varInv "a" = "a" := h1.1.symm
      have h2 := (h "a" (by decide)).1
      have ha : r.var "a" = "a" := by
        obtain ⟨z, hz⟩ := hr.2.1 "a"
        have := hr.2.2.2.2.1 z
        rw [hz, h1] at this
        rw [← this] at hz; exact hz
      rw [ha] at h2
      exact absurd h2 (by decide)

/-! #### (55): variables that no block drops -/

/--
  (55) is false for `id(3)`: the parameter from rule (34) and the result from rule (36) stay in the
  final state. Neither belongs to a block, so changing rule (40) does not affect this.
-/
theorem not_Tr_dom_eq_call
    : ¬ ∀ sh,
          .ofList sh ∈ TrLim P1 (.call "id" [.v (.z 3)]) σ0
          → ∃ σ', sh.last? = some σ' ∧ ∀ x, x ∈ σ0.dom ↔ x ∈ σ'.dom := by
  intro h
  obtain ⟨σ', hl, hd⟩ := h _ (call_mem i0 (.inl rfl))
  cases hl
  exact absurd ((hd "Y").mpr (by decide)) (by decide)

/--
  (55) is false for `{ let x = true; panic!() }`: evaluation stops at the panic, before rule (40) can
  drop `x`.
-/
theorem not_Tr_dom_eq_panic
    : ¬ ∀ sh,
          .ofList sh ∈ TrLim P0 (.block [.decl "x" (.v (.b true))] .panic) σ0
          → ∃ σ', sh.last? = some σ' ∧ ∀ x, x ∈ σ0.dom ↔ x ∈ σ'.dom := by
  intro h
  have hs : StepN P0 2 (.init σ0 (.block [.decl "x" (.v (.b true))] .panic))
      ⟨[.state σ0, .event u1 .panicEv u1], [⟨.block [] (.v (.tuple []))⟩]⟩ := by
    refine ⟨⟨[.state σ0, .state u1], [⟨.block [] .panic⟩]⟩,
        .update (by decide) rfl (by decide) ?_ (by decide),
      _, .eval (σ := u1) rfl (by decide)
        ⟨[.event u1 .panicEv u1], .empty, ?_, by decide, rfl, by decide⟩, rfl⟩
    · refine mem_eval_self (by simp [nextExp]) ?_
      simp only [evalBase]
      exact ⟨"a", ⟨by simp, by simp [RExp.declVars]⟩, by simp [RExp.rename]⟩
    · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  have hf
      : Final P0
          ⟨[.state σ0, .event u1 .panicEv u1], [⟨.block [] (.v (.tuple []))⟩]⟩ := by
    intro d hd
    cases hd with
    | eval _ hr _ => exact absurd hr (by decide)
    | call _ _ h => obtain ⟨_, _, _, h⟩ := h.invoked; cases h
  obtain ⟨σ', hl, hd⟩ := h _ (.inl ⟨_, ⟨_, stepN_steps hs, hf⟩, rfl⟩)
  cases hl
  exact absurd ((hd "a").mpr (by decide)) (by decide)

end Counterexamples
