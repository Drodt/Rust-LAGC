import RustLAGC.Compose.Lemmas

/-!
  Finite and infinite traces: the global semantics for all maximal runs (Def. 3.13), and equality modulo
  renaming (Def. 3.22). Used for Lemma 3.23 in `Determinism.lean`.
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

  The trace of an infinite run is finite if its steps add no states: it is `⟨σ⟩` for a loop whose body is
  the value `()`. If the body is the block `{ () }`, every iteration adds a state (Example 3.18).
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
  ∀ n,
    ∃ r : Renaming,
      r.bijective ∧ ∀ i < n, Option.Rel (TraceElem.eqModR r.call xs) (t1 i) (t2 i)

/-- On finite traces, `LimTrace.eqModR` is `SymTrace.eqModR`. -/
theorem LimTrace.eqModR_ofList (sh1 sh2 : SymTrace) (h1 : sh1.isConcrete)
    (h2 : sh2.isConcrete) (xs : List LVar)
    : (ofList sh1).eqModR (ofList sh2) xs ↔ SymTrace.eqModR sh1 sh2 h1 h2 xs := by
  have prefixes
      : (ofList sh1).eqModR (ofList sh2) xs
        ↔ ∃ r : Renaming,
            r.bijective ∧ (ofList sh1).eqModRWith r.call (ofList sh2) xs := by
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
  cases h with
  | panic hl => exact chop_rank (chop_states hl) i
  | eval _ _ h | call _ _ h | ret _ _ h =>
      obtain ⟨_, _, _, _, h, _⟩ := h; exact chop_rank h i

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

/-! ### Uniqueness -/

/-- `|Tr(e, σ)/≃_dom(σ)| = 1`: there is a trace, and any two traces are equal modulo renaming. -/
def TrUnique (P : RProg) (e : RExp) (σ : SymState) : Prop :=
  (∃ t, t ∈ TrLim P e σ) ∧ ∀ t1 ∈ TrLim P e σ, ∀ t2 ∈ TrLim P e σ, t1.eqModR t2 σ.dom
