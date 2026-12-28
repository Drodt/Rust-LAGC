import RustLAGC.Compose.Lemmas

/-!
  Lemma 3.23: the determinism of the semantics.

  - (53) is `Tr_unique`. Its existence half is proven, its uniqueness half is `sorry`.
  - (54) is `Tr_finite_or_infinite`. As in the paper it is a consequence of (53), which it takes as a
    hypothesis; it contains no `sorry`.
  - (55) is `Tr_dom_eq`, which is `sorry`.

  The section `Counterexamples` proves that none of the three holds for the current rules.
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

def LimTrace.eqModR (t1 t2 : LimTrace) (xs : List LVar) : Prop :=
  ∃ r : Renaming, r.bijective ∧ t1.eqModRWith r.call t2 xs

/-- On finite traces, `LimTrace.eqModR` is `SymTrace.eqModR`. -/
theorem LimTrace.eqModR_ofList (sh1 sh2 : SymTrace) (h1 : sh1.isConcrete)
    (h2 : sh2.isConcrete) (xs : List LVar)
    : (ofList sh1).eqModR (ofList sh2) xs ↔ SymTrace.eqModR sh1 sh2 h1 h2 xs := by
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
  refine ⟨.id, by simp, fun i => ?_⟩
  cases t i with
  | none => exact .none
  | some a =>
      refine .some ?_
      cases a with
      | state σ => exact .refl σ xs
      | event σ1 ev σ2 => exact ⟨.refl ev xs, .refl σ1 xs, .refl σ2 xs⟩

theorem LimTrace.eqModR.symm {t1 t2 : LimTrace} {xs : List LVar} (h : t1.eqModR t2 xs)
    : t2.eqModR t1 xs := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r.inv, r.inv_bij hr, fun i => ?_⟩
  have h := h i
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
  obtain ⟨r1, hr1, h1⟩ := h1
  obtain ⟨r2, hr2, h2⟩ := h2
  refine ⟨r1.compose r2, Renaming.compose_bij r1 r2 hr1 hr2, fun i => ?_⟩
  have h1 := h1 i
  have h2 := h2 i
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
  obtain ⟨_, _, h⟩ := h
  obtain ⟨sh, rfl⟩ := hf
  refine ⟨(List.range sh.length).map fun i => (t2 i).getD default, ?_⟩
  funext i
  have := h i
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

  Not provable yet, see `not_Tr_finite_or_infinite` (capture by a declaration) and
  `not_Tr_unique_match` (capture by a pattern, independent of blocks).
-/
theorem Tr_unique (P : RProg) (e : RExp) (σ : SymState) : TrUnique P e σ := by
  refine ⟨TrLim_nonempty P e σ, ?_⟩
  sorry

/--
  Lemma 3.23, (54), as a consequence of (53).

  (53) is a hypothesis instead of a use of `Tr_unique`, so that this proof does not depend on `sorry`.
  Without it the claim is false, see `not_Tr_finite_or_infinite`.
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
private abbrev ff : SVal := .val (.b false)

private theorem mem_eval_self {σ : SymState} {e : RExp} {c : ContTr}
    (hn : nextExp e RExp.isValue = (e, id)) (h : c ∈ evalBase σ e)
    : c ∈ eval σ e := by
  rwa [eval_of_nextExp_self σ e id hn]

/-! #### (54): variable capture -/

/-- `x = true` -/
private abbrev body (x : RVar) : RExp := .assign (.x x) (.v (.b true))

/-- `if y { 'l: loop { x = true } } else { () }` -/
private abbrev ifLoop (y x : RVar) : RExp := .ife (.x y) (.loop "l" (body x)) .unit

/-- `{ let x = true; let y = false; if x { 'l: loop { x = true } } else { () } }` -/
private abbrev eCap : RExp :=
  .block [.decl "x" (.v (.b true)), .decl "y" (.v (.b false))] (ifLoop "x" "x")

private abbrev P0 : RProg := .prog [] (.func "main" [] .unit)

-- `x` renamed to `y`, which the second declaration then captures
private abbrev s1 := σ0.insert "y" tt
private abbrev s2 := s1.insert "z" ff

private theorem captured
    : StepN P0 5 (.init σ0 eCap)
        ⟨[.state σ0, .state s1, .state s2], [⟨.v (.tuple [])⟩]⟩ := by
  refine ⟨
    ⟨[.state σ0, .state s1], [⟨.block [.decl "y" (.v (.b false))] (ifLoop "y" "y")⟩]⟩,
    .update (by decide) rfl (by decide) ?_ (by decide),
    ⟨[.state σ0, .state s1, .state s2], [⟨.block [] (ifLoop "z" "z")⟩]⟩,
    .update (by decide) rfl (by decide) ?_ (by decide),
    ⟨_, [⟨.block [] (.ife (.v (.b false)) (.loop "l" (body "z")) .unit)⟩]⟩,
    .silent (by decide) rfl (by decide) ?_,
    ⟨_, [⟨.block [] .unit⟩]⟩,
    .silent (by decide) rfl (by decide) ?_,
    _,
    .silent (by decide) rfl (by decide) ?_,
    rfl
  ⟩
  · refine mem_eval_self (by simp [nextExp]) ?_
    simp only [evalBase]
    exact ⟨"y", by decide, by simp [RExp.rename, RStmt.rename, RExp.unit]⟩
  · refine mem_eval_self (by simp [nextExp]) ?_
    simp only [evalBase]
    exact ⟨"z", by decide, by simp [RExp.rename, RExp.unit]⟩
  · rw [eval_eq_nextExp _ _ (by simp [RExp.unit])]; simp [nextExp, evalBase]
  · rw [eval_eq_nextExp _ _ (by simp [RExp.unit])]; simp [nextExp, evalBase]
  · rw [eval_eq_nextExp _ _ (by simp [RExp.unit])]; simp [nextExp, evalBase, RExp.unit]

-- `x` renamed to `a`: no capture, the loop runs forever
private abbrev u1 := σ0.insert "a" tt
private abbrev u2 := u1.insert "b" ff

/-- The run from the start of the loop; every third step adds a state. -/
private def loopRun : Nat → SymTrace → Config
  | 0, T => ⟨T, [⟨.block [] (.loop "l" (body "a"))⟩]⟩
  | 1, T => ⟨T, [⟨.block [] (.lframe "l" (body "a") (body "a"))⟩]⟩
  | 2, T => ⟨T ++ [.state u2], [⟨.block [] (.lframe "l" (body "a") .unit)⟩]⟩
  | n + 3, T => loopRun n (T ++ [.state u2])

private def trueRun : Nat → Config
  | 0 => .init σ0 eCap
  | 1 => ⟨[.state σ0, .state u1], [⟨.block [.decl "y" (.v (.b false))] (ifLoop "a" "a")⟩]⟩
  | 2 => ⟨[.state σ0, .state u1, .state u2], [⟨.block [] (ifLoop "a" "a")⟩]⟩
  | 3 =>
      ⟨
        [.state σ0, .state u1, .state u2],
        [⟨.block [] (.ife (.v (.b true)) (.loop "l" (body "a")) .unit)⟩]
      ⟩
  | n + 4 => loopRun n [.state σ0, .state u1, .state u2]

private theorem wf_states {L : List SymState} (h : ∀ σ ∈ L, σ.isConcrete)
    : wf (L.map .state) := by
  have he : ∀ L : List SymState, SymTrace.events (L.map .state) = [] := by
    intro L; induction L <;> simp_all [SymTrace.events]
  have hst : ∀ L : List SymState, SymTrace.states (L.map .state) = L := by
    intro L; induction L <;> simp_all
  have hsu : ∀ L : List SymState, eventsSurroundedByFittingStates (L.map .state) := by
    intro L; induction L <;> simp_all
  have hb : ∀ L : List SymState, wfBase (L.map .state) := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
        cases L with
        | nil => rfl
        | cons b L =>
            have := he (b :: L)
            simp only [List.map_cons] at this ih ⊢
            simp only [wfBase, this, ih, containsEv]; decide
  have hsy : SymTrace.symb (L.map .state) = [] := by
    rw [symb_eq_flatMap, hst, List.flatMap_eq_nil_iff]
    exact fun σ hσ => List.isEmpty_iff.mp (h σ hσ)
  simp only [wf, SymTrace.isConcrete, wellFormed, hsy, he, hsu, ← List.map_reverse, hb]
  simp

private theorem loopRun_step (n : Nat) (L : List SymState) (h : ∀ σ ∈ L, σ.isConcrete)
    (hl : L.getLast? = some u2)
    : Step P0 (loopRun n (L.map .state)) (loopRun (n + 1) (L.map .state)) := by
  have hlast : SymTrace.last? (L.map .state) = some u2 := by simp [SymTrace.last?, hl]
  have hrun : ∀ L : List SymState, SymTrace.running (L.map .state) := by
    intro L
    have : SymTrace.events (L.map .state) = [] := by
      induction L <;> simp_all [SymTrace.events]
    simp only [SymTrace.running, this]; rfl
  have happ : L.map _root_.TraceElem.state ++ [.state u2] = (L ++ [u2]).map .state := by simp
  have h' : ∀ σ ∈ L ++ [u2], σ.isConcrete := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact h σ hσ
    · rw [List.mem_singleton.mp hσ]; decide
  match n with
  | 0 =>
      refine .silent (wf_states h) hlast (hrun L) ?_
      rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  | 1 =>
      refine .update (wf_states h) hlast (hrun L) ?_ (by rw [happ]; exact wf_states h')
      rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  | 2 =>
      simp only [loopRun, happ]
      refine .silent (σ := u2) (wf_states h') (by simp [SymTrace.last?]) (hrun _) ?_
      rw [eval_eq_nextExp _ _ (by simp [RExp.unit])]; simp [nextExp, evalBase, RExp.unit]
  | n + 3 =>
      simp only [loopRun, happ]
      exact loopRun_step n (L ++ [u2]) h' (by simp)

private theorem trueRun_inf : InfRun P0 eCap σ0 trueRun := by
  refine ⟨rfl, fun n => ?_⟩
  match n with
  | 0 =>
      refine .update (by decide) rfl (by decide) ?_ (by decide)
      refine mem_eval_self (by simp [nextExp]) ?_
      simp only [evalBase]
      exact ⟨"a", by decide, by simp [RExp.rename, RStmt.rename, RExp.unit]⟩
  | 1 =>
      refine .update (σ := u1) (by decide) rfl (by decide) ?_ (by decide)
      refine mem_eval_self (by simp [nextExp]) ?_
      simp only [evalBase]
      exact ⟨"b", by decide, by simp [RExp.rename, RExp.unit]⟩
  | 2 =>
      refine .silent (σ := u2) (by decide) rfl (by decide) ?_
      rw [eval_eq_nextExp _ _ (by simp [RExp.unit])]; simp [nextExp, evalBase]
  | 3 =>
      refine .silent (σ := u2) (by decide) rfl (by decide) ?_
      rw [eval_eq_nextExp _ _ (by simp [RExp.unit])]; simp [nextExp, evalBase]
  | n + 4 => exact loopRun_step n [σ0, u1, u2] (by decide) rfl

private theorem loopRun_length (n : Nat) (T : SymTrace)
    : T.length + n / 3 ≤ (loopRun n T).sh.length := by
  match n with
  | 0 | 1 | 2 => simp [loopRun]
  | n + 3 =>
      have := loopRun_length n (T ++ [.state u2])
      simp only [loopRun, List.length_append, List.length_singleton] at this ⊢
      omega

/--
  (54) is false for the current rules, even for a closed expression, a program without functions and
  the empty state.

  Rule (38) only requires the new name to be fresh for the state, not for the rest of the block. In
  `{ let x = true; let y = false; if x { 'l: loop { x = true } } else { () } }` it can rename `x` to
  `y`. The condition then reads the second variable, and the program terminates instead of looping.
-/
theorem not_Tr_finite_or_infinite
    : ¬ ∀ (P : RProg) (e : RExp) (σ : SymState),
          (∀ t ∈ TrLim P e σ, t.Finite) ∨ (∀ t ∈ TrLim P e σ, ¬ t.Finite) := by
  intro h
  obtain ⟨t, ht⟩ := trueRun_inf.exists_lim
  rcases h P0 eCap σ0 with h | h
  · obtain ⟨sh, rfl⟩ := h t (.inr ⟨_, trueRun_inf, ht⟩)
    obtain ⟨N, hN⟩ := ht sh.length
    have h1 := hN (N + 3 * sh.length + 4) (by omega)
    have h2 := loopRun_length (N + 3 * sh.length) [.state σ0, .state u1, .state u2]
    simp only [LimTrace.ofList, trueRun] at h1
    rw [List.getElem?_eq_none (l := sh) le_rfl, List.getElem?_eq_none_iff] at h1
    simp only [List.length_cons, List.length_nil] at h2
    omega
  · refine h _ (.inl ⟨_, ⟨_, stepN_steps captured, final_value ?_⟩, rfl⟩) ⟨_, rfl⟩
    intro _ _ _ h; cases h

/-- Hence uniqueness, (53), is false for the current rules as well. -/
theorem not_Tr_unique : ¬ ∀ (P : RProg) (e : RExp) (σ : SymState), TrUnique P e σ :=
  fun h => not_Tr_finite_or_infinite fun P e σ => Tr_finite_or_infinite (h P e σ)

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
          ⟨i, ["X"], by decide, by decide, by decide, by simp [RExp.rename]⟩, rfl, rfl,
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
  refine ⟨r, hr, fun i => ?_⟩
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
  refine ⟨.id, by simp, fun i => ?_⟩
  match i with
  | 0 => exact .some (.refl v0 _)
  | 1 =>
      refine .some ⟨r, hr, fun _ _ => rfl, fun x hx => ⟨hx, ?_⟩, fun x hx => ⟨hx, ?_⟩⟩
      all_goals
        have hx : x = "r" ∨ x = "x" := by simpa using hx
        rcases hx with rfl | rfl <;> simp [r, β, Place.rename]
  | n + 2 => exact .none

/-! #### (53): capture by a pattern -/

/-- `fn f(n) { return match 5 { y => n } }` -/
private abbrev fnF : RFunc :=
  .func "f" ["n"] (.ret (.mtch (.v (.z 5)) [⟨.pv "y", .x "n"⟩]))

private abbrev P2 : RProg := .prog [fnF] (.func "main" [] .unit)

private abbrev m1 (X : LVar) := σ0.insert X (.val (.z 3))
private abbrev m2 (X : LVar) := (m1 X).insert "y" (.val (.z 5))

/-- The run of `f(3)` where the parameter is renamed to `X` and `w` is returned. -/
private abbrev matchTr (X : LVar) (w : Val) : SymTrace :=
  [
    .event σ0 (.invEv "f" i0 [.z 3]) σ0,
    .event σ0 (.invREv "f" i0 [.val (.z 3)]) (m1 X),
    .state (m2 X),
    .event (m2 X) (.retEv w) (m2 X)
  ]

-- As `chop` merges the state before an event into the event, the third state is not in the final trace.
private abbrev matchTr' (X : LVar) (w : Val) : SymTrace :=
  [
    .event σ0 (.invEv "f" i0 [.z 3]) σ0,
    .event σ0 (.invREv "f" i0 [.val (.z 3)]) (m1 X),
    .event (m2 X) (.retEv w) (m2 X),
    .event (m2 X) (.compREv i0 (.val w)) ((m2 X).insert "Z" (.val w))
  ]

private theorem match_mem (X : LVar) (w : Val)
    (h : X = "a" ∧ w = .z 3 ∨ X = "y" ∧ w = .z 5)
    : .ofList (matchTr' X w) ∈ TrLim P2 (.call "f" [.v (.z 3)]) σ0 := by
  have hX : X ∉ σ0.dom := by simp
  have hw1 : wf ((matchTr X w).take 1) := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hw2 : wf ((matchTr X w).take 2) := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hw3 : wf ((matchTr X w).take 3) := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hw4 : wf ((matchTr' X w).take 3) := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hw5 : wf (matchTr' X w) := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine .inl ⟨_, ⟨[⟨.v w⟩], stepN_steps (n := 7) ?_, final_value ?_⟩, rfl⟩
  · refine ⟨⟨(matchTr X w).take 1, [⟨.get i0⟩]⟩,
        .eval rfl (by decide) ⟨[.event σ0 (.invEv "f" i0 [.z 3]) σ0], .empty, ?_, rfl, rfl, hw1⟩,
      ⟨(matchTr X w).take 2, [⟨.ret (.mtch (.v (.z 5)) [⟨.pv "y", .x X⟩])⟩, ⟨.get i0⟩]⟩,
        .call (foo := fnF) rfl (by simp) ⟨invREvX σ0 "f" i0 [X],
          ⟨[(X, .z 3)].toAssocList, by simp⟩,
          ⟨i0, [X], by simp, by simp, by simp, by simp [RExp.rename, RArm.rename]⟩, ?_, ?_, hw2⟩,
      ⟨(matchTr X w).take 3, [⟨.ret (.x X)⟩, ⟨.get i0⟩]⟩,
        .update (σ := m1 X) hw2 rfl rfl ?_ hw3,
      ⟨(matchTr X w).take 3, [⟨.ret (.v w)⟩, ⟨.get i0⟩]⟩,
        .silent (σ := m2 X) hw3 rfl rfl ?_,
      ⟨(matchTr' X w).take 3, [⟨.unit⟩, ⟨.get i0⟩]⟩,
        .eval (σ := m2 X) rfl rfl
          ⟨[.event (m2 X) (.retEv w) (m2 X)], .empty, ?_, ?_, ?_, hw4⟩,
      ⟨matchTr' X w, [⟨.x "Z"⟩]⟩,
        .ret (σ := m2 X) rfl rfl ⟨compREvX (m2 X) i0 "Z", ⟨[("Z", w)].toAssocList, by simp⟩,
          ?_, ?_, ?_, hw5⟩,
      _, .silent (σ := (m2 X).insert "Z" (.val w)) hw5 rfl rfl ?_, rfl⟩
    all_goals rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | rfl
      | (rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase])
  · intro _ _ _ h; cases h

/--
  (53) is false for `f(3)` with `fn f(n) { return match 5 { y => n } }`: rule (34) can rename `n` to
  `y`, and then rule (31) overwrites it. The call returns 3 or 5. There is no block, so (31) has to
  rename the variables of a pattern to fresh ones, like (38) does for declarations.
-/
theorem not_Tr_unique_match : ¬ TrUnique P2 (.call "f" [.v (.z 3)]) σ0 := by
  intro h
  obtain ⟨_, _, h⟩ := h.2 _ (match_mem "a" (.z 3) (.inl ⟨rfl, rfl⟩))
    _ (match_mem "y" (.z 5) (.inr ⟨rfl, rfl⟩))
  have h : Option.Rel _ (some _) (some _) := h 2
  cases h with
  | some h =>
      obtain ⟨r, _, _, _, h⟩ := h.1
      simp at h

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
      exact ⟨"a", by decide, by simp [RExp.rename]⟩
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
