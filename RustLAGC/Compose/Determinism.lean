import RustLAGC.Compose.Scopes
import RustLAGC.Compose.SimStep

/-!
  Lemma 3.23: the determinism of the semantics.

  - (54) is `Tr_unique`. Its proof is a simulation: two configurations that are equal up to names
    (`Sim`) take steps to configurations that are equal up to names (`Sim.step`).
  - (55) is `Tr_finite_or_infinite`. As in the paper it is a consequence of (54), which it takes as a
    hypothesis.
  - (56) is `Tr_dom_eq`, for runs that end with a single value. Its proof is an invariant: the state holds
    exactly the initial variables and those in the scopes of the open blocks (`Scoped`). Runs that end
    with a panic are included, since rule `Step.panic` replaces the call stack by `()`; see
    `Tr_dom_eq_panic`.

  The section `Counterexamples` proves that (54) and (56) need their hypotheses on `e` and `σ`, and that
  (56) does not hold for all maximal traces.
-/

open SymTrace

/-! ### Lemma 3.23 -/

/--
  Lemma 3.23, (54).

  `P.wf` ensures that all variables in the functions of `P` are bound, and that they contain no
  reference values. As `e` is an arbitrary expression and not a part of `P`, it has to satisfy both as
  well, with its variables bound in `σ`: see `not_Tr_unique_free` and `not_Tr_unique_ref`. For a whole
  program `P.wf` is enough, see `RProg.Tr_unique`. A dangling reference in `σ` would refer to the name
  that rule (30) may pick, see `not_Tr_unique_dangling`.

  Rules (14) and (15) must not pick a borrow identifier that occurs in the expression or on the call
  stack. Otherwise, the two references in `f(&x, &x)` could get the same identifier or different ones.

  Rules (30), (35), (38) and (40) must not pick the name of a variable that rule (32) has dropped.
  Otherwise, a dangling reference could refer to the new variable. Rust does not allow this, but
  `P.wf` does not exclude dangling references; see `Used`.
-/
theorem Tr_unique (P : RProg) (e : RExp) (σ : SymState) (hP : P.wf)
    (he : e.varsBound σ.dom) (hs : e.isSource) (hσ : σ.refsBound)
    : TrUnique P e σ := by
  refine ⟨TrLim_nonempty P e σ, ?_⟩
  by_cases hc : σ.isConcrete
  · have h0 := Similar.init hc he hs hσ
    rintro t1 (⟨sh1, ⟨k1, h1, hf1⟩, rfl⟩ | ⟨r1, ⟨h1, hr1⟩, hl1⟩)
      t2 (⟨sh2, ⟨k2, h2, hf2⟩, rfl⟩ | ⟨r2, ⟨h2, hr2⟩, hl2⟩)
    · obtain ⟨r, hr, h⟩ := (h0.final hP h1 hf1 h2 hf2).eqModR
      exact fun _ => ⟨r, hr, fun i _ => h i⟩
    · rw [← h2] at h0
      exact (h0.not_final hP (h2 ▸ h1) hf1 hr2).elim
    · rw [← h1] at h0
      exact (h0.not_final hP (h1 ▸ h2) hf2 hr1).elim
    · -- the first `n` positions do not change anymore after `N` steps
      intro n
      have bound : ∀ (r : Nat → Config) (t : LimTrace), IsLim (fun n => (r n).sh) t
          → ∃ N, ∀ m ≥ N, ∀ i < n, (r m).sh[i]? = t i := by
        intro r t hl
        induction n with
        | zero => exact ⟨0, by simp⟩
        | succ n ih =>
            obtain ⟨N, hN⟩ := ih
            obtain ⟨M, hM⟩ := hl n
            refine ⟨max N M, fun m hm i hi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
            · exact hN m (by omega) i hi
            · exact hM m (by omega)
      obtain ⟨N1, hN1⟩ := bound r1 t1 hl1
      obtain ⟨N2, hN2⟩ := bound r2 t2 hl2
      rw [← h1] at h0
      have h0 : Similar σ.dom (r1 0) (r2 0) := by rw [h2, ← h1]; exact h0
      obtain ⟨r, hr, h⟩ := (h0.infinite hP hr1 hr2 (max N1 N2)).eqModR
      refine ⟨r, hr, fun i hi => ?_⟩
      rw [← hN1 _ (Nat.le_max_left N1 N2) i hi, ← hN2 _ (Nat.le_max_right N1 N2) i hi]
      exact h i
  · -- no step is possible, so `⟨σ⟩` is the only trace
    have only : ∀ t ∈ TrLim P e σ, t = .ofList (singleton σ) := by
      rintro t (⟨sh, ⟨k, h, _⟩, rfl⟩ | ⟨r, ⟨h, hr⟩, _⟩)
      · rcases h.cases_head with h | ⟨_, h, _⟩
        · cases h; rfl
        · exact absurd h.init_isConcrete hc
      · exact absurd (Step.init_isConcrete (h ▸ hr 0)) hc
    intro t1 h1 t2 h2
    rw [only t1 h1, only t2 h2]
    exact .refl _ _

/-- (54) for the traces `Tr(P)` of a well-formed program. -/
theorem RProg.Tr_unique (P : RProg) (hP : P.wf)
    : TrUnique P (.call P.main.iden []) SymState.empty :=
  _root_.Tr_unique P _ _ hP (by simp [RExp.varsBound]) (by simp [RExp.isSource]) (by simp)

/--
  Lemma 3.23, (55), as a consequence of (54).

  As (54) is a hypothesis, this also applies to a trace set that is known to be unique for another reason
  than the assumptions of `Tr_unique`.
-/
theorem Tr_finite_or_infinite {P : RProg} {e : RExp} {σ : SymState} (h : TrUnique P e σ)
    : (∀ t ∈ TrLim P e σ, t.Finite) ∨ (∀ t ∈ TrLim P e σ, ¬ t.Finite) := by
  by_cases hf : ∃ t ∈ TrLim P e σ, t.Finite
  · obtain ⟨t, ht, hf⟩ := hf
    exact .inl fun t' ht' => (h.2 t ht t' ht').finite hf
  · exact .inr fun t ht hf' => hf ⟨t, ht, hf'⟩

/--
  Lemma 3.23, (56): if the evaluation ends with a single value, the last state has the same variables as
  the first one. The call stack is not normalized, so the last expression `e'` can also be a tuple or an
  array of values. For a value, `RExp.normalize_v` proves `hv`.

  The hypotheses are those of `Tr_unique`, except for `σ.refsBound`, which is not needed. Free variables
  could be added by an assignment, see `not_Tr_dom_eq_free`, and `e.isSource` excludes blocks that already
  have a scope at the start, see `not_Tr_dom_eq_scope`.

  The paper states (56) for all traces. But the evaluation can also get stuck, for example at `!()`, see
  `not_Tr_dom_eq_stuck`. A panic does not get stuck, see `Tr_dom_eq_panic`.
-/
theorem Tr_dom_eq (P : RProg) (e : RExp) (σ : SymState) (hP : P.wf)
    (he : e.varsBound σ.dom) (hs : e.isSource) {sh : SymTrace} {e' : RExp} {v : Val}
    (h : Steps P (.init σ e) ⟨sh, [⟨e'⟩]⟩) (hv : e'.normalize = .v v)
    : ∃ σ', sh.last? = some σ' ∧ ∀ x, x ∈ σ.dom ↔ x ∈ σ'.dom := by
  by_cases hc : σ.isConcrete
  · have key : ∀ d, Steps P (.init σ e) d → Scoped σ.dom d :=
      fun d h => by
        induction h with
        | refl => exact .init hc he hs
        | tail _ h ih => exact ih.step hP h
    obtain ⟨σ', hl, hd⟩ := (key _ h).dom_eq hv
    exact ⟨σ', hl, fun x => (hd x).symm⟩
  · -- no step is possible
    rcases h.cases_head with h | ⟨_, h, _⟩
    · cases h; exact ⟨σ, rfl, fun _ => .rfl⟩
    · exact absurd h.init_isConcrete hc

/-- After a panic, a maximal run ends with `()` as its only expression. -/
theorem final_panic {P : RProg} {c : Config} {σ : SymState} (hw : wf c.sh)
    (hl : c.sh.last? = some σ) (hp : c.sh.events.getLast? = some .panicEv)
    (hf : Final P c)
    : c.k = [⟨.unit⟩] := by
  by_contra hk
  exact hf _ (.panic hl hp hk
    (wf_state_iff.mpr ⟨hw, SymState.removeAll_isConcrete _ (last_isConcrete hw hl)⟩))

/-- (56) for all traces that end with a panic, no matter where it occurs. -/
theorem Tr_dom_eq_panic (P : RProg) (e : RExp) (σ : SymState) (hP : P.wf)
    (he : e.varsBound σ.dom) (hs : e.isSource) {sh : SymTrace} (h : sh ∈ Tr P e σ)
    (hp : sh.events.getLast? = some .panicEv)
    : ∃ σ', sh.last? = some σ' ∧ ∀ x, x ∈ σ.dom ↔ x ∈ σ'.dom := by
  obtain ⟨k, h, hf⟩ := h
  have hc : σ.isConcrete := by
    rcases h.cases_head with h | ⟨_, h, _⟩
    · cases h; simp at hp
    · exact h.init_isConcrete
  have hk : ∀ d, Steps P (.init σ e) d → Scoped σ.dom d :=
    fun d h => by
      induction h with
      | refl => exact .init hc he hs
      | tail _ h ih => exact ih.step hP h
  obtain ⟨_, _, hw, hl, _⟩ := hk _ h
  obtain rfl : k = [⟨.unit⟩] := final_panic hw hl hp hf
  exact Tr_dom_eq P e σ hP he hs h (RExp.normalize_v _)

/-- (56) for a well-formed program: if it ends with a value, all variables have been dropped. -/
theorem RProg.Tr_dom_eq (P : RProg) (hP : P.wf) {sh : SymTrace} {e : RExp} {v : Val}
    (h : Steps P (.init SymState.empty (.call P.main.iden [])) ⟨sh, [⟨e⟩]⟩)
    (hv : e.normalize = .v v)
    : ∃ σ', sh.last? = some σ' ∧ σ'.dom = [] := by
  obtain ⟨σ', hl, hd⟩ :=
    _root_.Tr_dom_eq P _ _ hP (by simp [RExp.varsBound]) (by simp [RExp.isSource]) h hv
  exact ⟨
    σ',
    hl,
    List.eq_nil_iff_forall_not_mem.mpr fun x hx => by simpa using (hd x).mpr hx
  ⟩

/-!
  ### Counterexamples

  Each of the hypotheses of `Tr_unique` on `e` and `σ` is necessary: (54) is false if any one of them is
  dropped. The same holds for the hypotheses of `Tr_dom_eq` on `e`, and for its restriction to runs that
  end with a single value.
-/

section Counterexamples

private abbrev σ0 := SymState.empty
private abbrev tt : SVal := .val (.b true)

private theorem mem_eval_self {σ : SymState} {e : RExp} {used : Used} {c : ContTr}
    (hn : nextExp e RExp.isValue = (e, id)) (h : c ∈ evalBase σ e used)
    (hz : e.normalize = e := by simp [RExp.normalize, RStmt.normalize, RExp.unit])
    : c ∈ eval σ e.normalize used := by
  rwa [hz, eval_of_nextExp_self σ e id hn]

private abbrev u1 := σ0.insert "a" tt
private abbrev P0 : RProg := .prog [] (.func "main" [] .unit)

/-! #### (54) without `e.varsBound σ.dom` -/

/-- `{ let x = true; return y }` -/
private abbrev eFree : RExp := .block [.decl "x" (.v (.b true))] (.ret (.x "y"))

private theorem free_mem (X : LVar) (b : Bool)
    (h : X = "a" ∧ b = false ∨ X = "y" ∧ b = true)
    : .ofList [.state σ0, .state (σ0.insert X tt), .event σ0 (.retEv (.b b)) σ0]
      ∈ TrLim P0 eFree σ0 := by
  refine .inl ⟨_, ⟨[⟨.unit⟩], stepN_steps (n := 4) ?_, ?_⟩, rfl⟩
  · refine ⟨⟨[.state σ0, .state (σ0.insert X tt)], [⟨.block [] (.ret (.x "y")) [X]⟩]⟩,
        .update (σ := σ0) (by decide) rfl (by decide) ?_ ?_,
      ⟨_, [⟨.block [] (.ret (.v (.b b))) [X]⟩]⟩, .silent (σ := σ0.insert X tt) ?_ rfl rfl ?_,
      ⟨[.state σ0, .state (σ0.insert X tt), .state σ0], [⟨.ret (.v (.b b))⟩]⟩,
        .update (σ := σ0.insert X tt) ?_ rfl rfl ?_ ?_,
      _, .eval (σ := σ0) rfl rfl ⟨[.event σ0 (.retEv (.b b)) σ0], .empty, ?_, rfl, rfl, ?_⟩, rfl⟩
    · refine mem_eval_self (by simp [nextExp]) ?_
      simp only [evalBase]
      exact ⟨X, ⟨by simp, by simp [RExp.declVars], rfl⟩, by simp [RExp.rename]⟩
    all_goals rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | decide
      | (normalized_eval; rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]; done)
      | (normalized_eval; rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]; rfl)
  · intro d hd
    cases hd with
    | eval _ hr _ => cases hr
    | call _ _ h => obtain ⟨_, _, _, h⟩ := h.invoked; cases h
    | panic _ h => cases h

/--
  (54) is false for `{ let x = true; return y }` in the empty state: `y` is neither in the state nor
  declared, so rule (30) can rename `x` to `y`. So `Tr_unique` needs `e.varsBound σ.dom`.
-/
theorem not_Tr_unique_free
    : ¬ ∀ (P : RProg) (e : RExp) (σ : SymState),
          P.wf → e.isSource → σ.refsBound → TrUnique P e σ := by
  intro h
  have hP : P0.wf := by simp [RExp.unit, RExp.varsBound, RExp.isSource]
  obtain ⟨_, _, h⟩ := (h P0 eFree σ0 hP (by simp [RExp.isSource]) (by simp)).2 _ (free_mem "a" false (.inl ⟨rfl, rfl⟩))
    _ (free_mem "y" true (.inr ⟨rfl, rfl⟩)) 3
  have h : Option.Rel _ (some _) (some _) := h 2 (by omega)
  cases h with
  | some h =>
      obtain ⟨r, _, _, _, h⟩ := h.1
      simp at h

/-! #### (54) without `σ.refsBound` -/

private abbrev d0 := σ0.insert "r" (.val (.refS (.pV "a") ⟨"0"⟩))

private theorem dang_mem (X : LVar) (hX : X = "a" ∨ X = "c")
    : .ofList [.state d0, .state (d0.insert X tt), .state d0]
      ∈ TrLim P0 (.block [.decl "x" (.v (.b true))] .unit) d0 := by
  have hw : wf [.state d0, .state (d0.insert X tt)] := by rcases hX with rfl | rfl <;> decide
  have hw' : wf [.state d0, .state (d0.insert X tt), .state d0] := by
    rcases hX with rfl | rfl <;> decide
  refine .inl ⟨_, ⟨[⟨.unit⟩], stepN_steps (n := 2) ?_, final_value ?_ ?_⟩, rfl⟩
  · refine ⟨⟨_, [⟨.block [] .unit [X]⟩]⟩, .update (σ := d0) (by decide) rfl rfl ?_ hw,
      _, .update (σ := d0.insert X tt) hw rfl rfl ?_ hw', rfl⟩
    · refine mem_eval_self (by simp [nextExp]) ?_
      simp only [evalBase]
      exact ⟨X, ⟨by rcases hX with rfl | rfl <;> decide, by simp [RExp.declVars, RExp.unit],
          by rcases hX with rfl | rfl <;> decide⟩, by simp [RExp.rename, RExp.unit]⟩
    · normalized_eval
      rw [eval_eq_nextExp _ _ (by simp [RExp.unit])]
      rcases hX with rfl | rfl <;> simp [nextExp, evalBase, RExp.unit]
  · intro _ _ _ h; cases h
  · intro h; cases h

/-- In the first state, the reference in `r` refers to the new variable, in the second one it does not. -/
private theorem dang_ne (xs : List LVar)
    : ¬ (d0.insert "a" tt).eqModR (d0.insert "c" tt) xs := by
  intro h
  obtain ⟨r, hr, _, h, _⟩ := h
  have h1 := (h "r" (by decide)).2
  have hrr : r.var "r" = "r" := by
    have hm := (h "r" (by decide)).1
    have hm : r.var "r" = "c" ∨ r.var "r" = "r" := by simpa using hm
    refine hm.resolve_left fun hc => ?_
    rw [hc] at h1
    simp at h1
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

/--
  (54) is false for `{ let x = true; () }` if the state contains a reference to a variable `a` that is
  not in the state: rule (30) can rename `x` to `a`, and the reference then refers to `x`. So `Tr_unique`
  needs `σ.refsBound`.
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
      exact dang_ne _ h

/-! #### (54) without `e.isSource` -/

private abbrev s0 := σ0.insert "r" (.val (.tuple []))

private theorem lit_mem (X : LVar) (hX : X = "a" ∨ X = "c")
    : .ofList [.state s0, .state (s0.insert X tt), .state (d0.insert X tt), .state d0]
      ∈ TrLim P0
          (.block [.decl "x" (.v (.b true))]
            (.assign (.x "r") (.v (.refS (.pV "a") ⟨"0"⟩))))
          s0 := by
  have hw : wf [.state s0, .state (s0.insert X tt), .state (d0.insert X tt)] := by
    rcases hX with rfl | rfl <;> decide
  have hw' : wf [.state s0, .state (s0.insert X tt), .state (d0.insert X tt), .state d0] := by
    rcases hX with rfl | rfl <;> decide
  have hi : (s0.insert X tt).insert "r" (.val (.refS (.pV "a") ⟨"0"⟩)) = d0.insert X tt := by
    rcases hX with rfl | rfl <;> rfl
  refine .inl ⟨_, ⟨[⟨.unit⟩], stepN_steps (n := 3) ?_, final_value ?_ ?_⟩, rfl⟩
  · refine ⟨
      ⟨[.state s0, .state (s0.insert X tt)],
        [⟨.block [] (.assign (.x "r") (.v (.refS (.pV "a") ⟨"0"⟩))) [X]⟩]⟩,
      .update (σ := s0) (by decide) rfl rfl ?_ ?_,
      ⟨[.state s0, .state (s0.insert X tt), .state (d0.insert X tt)], [⟨.block [] .unit [X]⟩]⟩,
      .update (σ := s0.insert X tt) ?_ rfl rfl ?_ hw,
      _,
      .update (σ := d0.insert X tt) hw rfl rfl ?_ hw',
      rfl
    ⟩
    · refine mem_eval_self (by simp [nextExp]) ?_
      simp only [evalBase]
      exact ⟨X, ⟨by rcases hX with rfl | rfl <;> decide, by simp [RExp.declVars],
          by rcases hX with rfl | rfl <;> decide⟩, by simp [RExp.rename]⟩
    · rcases hX with rfl | rfl <;> decide
    · rcases hX with rfl | rfl <;> decide
    · normalized_eval
      rw [eval_eq_nextExp _ _ (by simp)]
      simp only [nextExp]
      rw [← hi]; simp [evalBase]
    · normalized_eval
      rw [eval_eq_nextExp _ _ (by simp [RExp.unit])]
      rcases hX with rfl | rfl <;> simp [nextExp, evalBase, RExp.unit]
  · intro _ _ _ h; cases h
  · intro h; cases h

/--
  (54) is false for `{ let x = true; r = RefS(a, 0) }`, although all variables are bound: rule (30) can
  rename `x` to `a`, and the reference then refers to `x`. So `Tr_unique` needs `e.isSource`.
-/
theorem not_Tr_unique_ref
    : ¬ ∀ (P : RProg) (e : RExp) (σ : SymState),
          P.wf → e.varsBound σ.dom → σ.refsBound → TrUnique P e σ := by
  intro h
  have hP : P0.wf := by simp [RExp.unit, RExp.varsBound, RExp.isSource]
  obtain ⟨_, _, h⟩ := (h P0 _ s0 hP (by simp [RExp.varsBound]) (by simp)).2
    _ (lit_mem "a" (.inl rfl)) _ (lit_mem "c" (.inr rfl)) 3
  have h : Option.Rel _ (some _) (some _) := h 2 (by omega)
  cases h with
  | some h => exact dang_ne _ h

/-! #### (56) without `e.varsBound σ.dom` -/

/--
  (56) is false for `x = true` in the empty state: the assignment adds the unbound variable `x`. So
  `Tr_dom_eq` needs `e.varsBound σ.dom`.
-/
theorem not_Tr_dom_eq_free
    : ¬ ∀ (P : RProg) (e : RExp) (σ : SymState) (sh : SymTrace) (v : Val),
          P.wf
          → e.isSource
          → Steps P (.init σ e) ⟨sh, [⟨.v v⟩]⟩
          → ∃ σ', sh.last? = some σ' ∧ ∀ x, x ∈ σ.dom ↔ x ∈ σ'.dom := by
  intro h
  have hP : P0.wf := by simp [RExp.unit, RExp.varsBound, RExp.isSource]
  have hs : StepN P0 1 (.init σ0 (.assign (.x "x") (.v (.b true))))
      ⟨[.state σ0, .state (σ0.insert "x" tt)], [⟨.unit⟩]⟩ := by
    refine ⟨_, .update (by decide) rfl (by decide) ?_ (by decide), rfl⟩
    normalized_eval
    rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  obtain ⟨σ', hl, hd⟩ := h _ _ _ _ _ hP (by simp [RExp.isSource]) (stepN_steps hs)
  cases hl
  exact absurd ((hd "x").mpr (by decide)) (by decide)

/-! #### (56) without `e.isSource` -/

/--
  (56) is false for the block `{ () }` if its scope already contains the variable `a` of the state: rule
  (32) drops `a`. So `Tr_dom_eq` needs `e.isSource`.
-/
theorem not_Tr_dom_eq_scope
    : ¬ ∀ (P : RProg) (e : RExp) (σ : SymState) (sh : SymTrace) (v : Val),
          P.wf
          → e.varsBound σ.dom
          → Steps P (.init σ e) ⟨sh, [⟨.v v⟩]⟩
          → ∃ σ', sh.last? = some σ' ∧ ∀ x, x ∈ σ.dom ↔ x ∈ σ'.dom := by
  intro h
  have hP : P0.wf := by simp [RExp.unit, RExp.varsBound, RExp.isSource]
  have hs : StepN P0 1 (.init u1 (.block [] .unit ["a"])) ⟨[.state u1, .state σ0], [⟨.unit⟩]⟩ := by
    refine ⟨_, .update (by decide) rfl (by decide) ?_ (by decide), rfl⟩
    normalized_eval
    rw [eval_eq_nextExp _ _ (by simp [RExp.unit])]; simp [nextExp, evalBase, RExp.unit]
  obtain ⟨σ', hl, hd⟩ := h _ _ _ _ _ hP (by simp [RExp.varsBound, RExp.unit]) (stepN_steps hs)
  cases hl
  exact absurd ((hd "a").mp (by decide)) (by decide)

/-! #### (56) for traces that end without a value -/

/--
  (56) is false for `{ let x = true; !() }`: no rule applies to `!()`, so the evaluation is stuck with `x`
  in the state. So `Tr_dom_eq` needs the restriction to runs that end with a single value. A type system
  has to exclude such expressions.
-/
theorem not_Tr_dom_eq_stuck
    : ¬ ∀ (P : RProg) (e : RExp) (σ : SymState) (sh : SymTrace),
          P.wf
          → e.varsBound σ.dom
          → e.isSource
          → σ.refsBound
          → sh ∈ Tr P e σ
          → ∃ σ', sh.last? = some σ' ∧ ∀ x, x ∈ σ.dom ↔ x ∈ σ'.dom := by
  intro h
  have hP : P0.wf := by simp [RExp.unit, RExp.varsBound, RExp.isSource]
  have hs : StepN P0 1 (.init σ0 (.block [.decl "x" (.v (.b true))] (.not .unit)))
      ⟨[.state σ0, .state u1], [⟨.block [] (.not .unit) ["a"]⟩]⟩ := by
    refine ⟨_, .update (by decide) rfl (by decide) ?_ (by decide), rfl⟩
    refine mem_eval_self (by simp [nextExp]) ?_
    simp only [evalBase]
    exact ⟨"a", ⟨by simp, by simp [RExp.declVars, RExp.unit], by decide⟩,
      by simp [RExp.rename, RExp.unit]⟩
  have hf : Final P0 ⟨[.state σ0, .state u1], [⟨.block [] (.not .unit) ["a"]⟩]⟩ := by
    intro d hd
    cases hd with
    | eval _ _ h =>
        obtain ⟨_, _, h, _⟩ := h
        rw [
          show (RExp.block [] (.not .unit) ["a"]).normalize = .block [] (.not .unit) ["a"] by
            simp [RExp.normalize, RExp.unit], eval_eq_nextExp _ _ (by simp [RExp.unit])]
          at h
        simp [nextExp, evalBase, replaceCont, RExp.unit] at h
        obtain ⟨_, h, _⟩ := h
        exact h
    | call _ _ h => obtain ⟨_, _, _, h⟩ := h.invoked; cases h
    | panic _ h => cases h
  obtain ⟨σ', hl, hd⟩ := h _ _ _ _ hP (by simp [RExp.varsBound, RExp.unit])
    (by simp [RExp.isSource, RExp.unit]) (by simp) ⟨_, stepN_steps hs, hf⟩
  cases hl
  exact absurd ((hd "a").mpr (by decide)) (by decide)

end Counterexamples

/-! ### A panic in a function -/

section Examples

private abbrev i0 : CId := ⟨0⟩
private abbrev P1 : RProg := .prog [.func "f" [] .panic] (.func "main" [] .unit)

/--
  `{ let x = true; f() }` with `fn f() { panic!() }`: after the panic, the caller still waits for the
  result, with `x` in its scope. Rule `Step.panic` drops `x` and ends the evaluation with `()`.
-/
example
    : [
        .state σ0,
        .event u1 (.invEv "f" i0 []) u1,
        .event u1 (.invREv "f" i0 []) u1,
        .event u1 .panicEv u1,
        .state σ0
      ]
      ∈ Tr P1 (.block [.decl "x" (.v (.b true))] (.call "f" [])) σ0 := by
  let t : SymTrace :=
    [
      .state σ0,
      .event u1 (.invEv "f" i0 []) u1,
      .event u1 (.invREv "f" i0 []) u1,
      .event u1 .panicEv u1,
      .state σ0
    ]
  have hw : ∀ n ≤ 5, wf (t.take n) := by decide
  let k : List ContMarker := [⟨.unit⟩, ⟨.block [] (.get i0) ["a"]⟩]
  have hx : Step P1 ⟨t.take 4, k⟩ ⟨t, [⟨.unit⟩]⟩ := by
    have ho : openScopes k = ["a"] := by simp [k, openScopes, RExp.openScopes, RExp.unit]
    have h := Step.panic (P := P1) (sh := t.take 4) (σ := u1) (k := k) rfl rfl (by simp [k])
      (by rw [ho]; decide)
    rw [ho] at h
    exact h
  refine ⟨[⟨.unit⟩], stepN_steps (n := 6) ?_, final_value ?_ ?_⟩
  · refine ⟨⟨[.state σ0, .state u1], [⟨.block [] (.call "f" []) ["a"]⟩]⟩,
        .update (by decide) rfl (by decide) ?_ (by decide),
      ⟨t.take 2, [⟨.block [] (.get i0) ["a"]⟩]⟩,
        .eval (σ := u1) rfl rfl
          ⟨[.event u1 (.invEv "f" i0 []) u1], .empty, ?_, rfl, rfl, hw 2 (by omega)⟩,
      ⟨t.take 3, [⟨.block [] .panic⟩, ⟨.block [] (.get i0) ["a"]⟩]⟩,
        .call (σ := u1) (foo := .func "f" [] .panic) rfl (by simp)
          ⟨invREvX u1 "f" i0 [], .empty,
            ⟨i0, [], by decide, by decide, by decide, by simp, by simp [RExp.renameAll]⟩,
            rfl, rfl, hw 3 (by omega)⟩,
      ⟨t.take 3 ++ [.state u1], [⟨.panic⟩, ⟨.block [] (.get i0) ["a"]⟩]⟩,
        .update (σ := u1) (σ' := u1) (hw 3 (by omega)) rfl rfl ?_ (by decide),
      ⟨t.take 4, [⟨.unit⟩, ⟨.block [] (.get i0) ["a"]⟩]⟩, .eval (σ := u1) rfl rfl
        ⟨[.event u1 .panicEv u1], .empty, ?_, rfl, rfl, hw 4 (by omega)⟩,
      _, hx, rfl⟩
    · normalized_eval
      rw [eval_of_nextExp_self _ _ id (by simp [nextExp])]
      simp only [evalBase]
      exact ⟨"a", ⟨by simp, by simp [RExp.declVars], by decide⟩, by simp [RExp.rename]⟩
    · normalized_eval
      rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase, replaceCont]
    · normalized_eval
      rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
    · normalized_eval
      rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase, RExp.unit]
  · intro _ _ _ h; cases h
  · intro _; rfl

end Examples
