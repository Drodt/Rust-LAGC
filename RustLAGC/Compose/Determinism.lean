import RustLAGC.Compose.SimStep

/-!
  Lemma 3.23: the determinism of the semantics.

  - (53) is `Tr_unique`. Its proof is a simulation: two configurations that are equal up to names
    (`Sim`) take steps to configurations that are equal up to names (`Sim.step`).
  - (54) is `Tr_finite_or_infinite`. As in the paper it is a consequence of (53), which it takes as a
    hypothesis; it contains no `sorry`.
  - (55) is `Tr_dom_eq`, which is `sorry`.

  The section `Counterexamples` proves that (53) needs its hypotheses on `e`, and that
  (55) does not hold as stated.
-/

open SymTrace

/-! ### Lemma 3.23 -/

/--
  Lemma 3.23, (53).

  `P.wf` ensures that all variables in the functions of `P` are bound, and that they contain no
  reference values. As `e` is an arbitrary expression and not a part of `P`, it has to satisfy both as
  well, with its variables bound in `σ`: see `not_Tr_unique` and `not_Tr_unique_ref`. For a whole
  program `P.wf` is enough, see `RProg.Tr_unique`. A dangling reference in `σ` would refer to the name
  that rule (38) may pick, see `not_Tr_unique_dangling`.

  Rules (14) and (15) must not pick a borrow identifier that occurs in the expression or on the call
  stack. Otherwise, the two references in `f(&x, &x)` could get the same identifier or different ones.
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

/-- (53) for the traces `Tr(P)` of a well-formed program. -/
theorem RProg.Tr_unique (P : RProg) (hP : P.wf)
    : TrUnique P (.call P.main.iden []) SymState.empty :=
  _root_.Tr_unique P _ _ hP (by simp [RExp.varsBound]) (by simp [RExp.isSource]) (by simp)

/--
  Lemma 3.23, (54), as a consequence of (53).

  As (53) is a hypothesis, this also applies to a trace set that is known to be unique for another reason
  than the assumptions of `Tr_unique`.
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

private theorem mem_eval_self {σ : SymState} {e : RExp} {used : BId → Bool} {c : ContTr}
    (hn : nextExp e RExp.isValue = (e, id)) (h : c ∈ evalBase σ e used)
    : c ∈ eval σ e used := by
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
    · rw [eval_eq_nextExp _ _ (by simp)]
      simp [nextExp, evalBase, replaceCont, Config.containsBId, RExp.containsBId,
        SymTrace.returned?]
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

/-- In the first state, the reference in `r` refers to the new variable, in the second one it does not. -/
private theorem dang_ne : ¬ (d0.insert "a" tt).eqModR (d0.insert "c" tt) ["r"] := by
  intro h
  obtain ⟨r, hr, hx, h, _⟩ := h
  have hrr : r.var "r" = "r" := hx "r" (by simp)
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
      exact dang_ne h

/-! #### (53): reference values in the expression -/

private abbrev s0 := σ0.insert "r" (.val (.tuple []))

private theorem lit_mem (X : LVar) (hX : X = "a" ∨ X = "c")
    : .ofList [.state s0, .state (s0.insert X tt), .state (d0.insert X tt)]
      ∈ TrLim P0
          (.block [.decl "x" (.v (.b true))]
            (.assign (.x "r") (.v (.refS (.pV "a") ⟨"0"⟩))))
          s0 := by
  have hw : wf [.state s0, .state (s0.insert X tt), .state (d0.insert X tt)] := by
    rcases hX with rfl | rfl <;> decide
  have hi : (s0.insert X tt).insert "r" (.val (.refS (.pV "a") ⟨"0"⟩)) = d0.insert X tt := by
    rcases hX with rfl | rfl <;> rfl
  refine .inl ⟨_, ⟨[⟨.unit⟩], stepN_steps (n := 3) ?_, final_value ?_⟩, rfl⟩
  · refine ⟨
      ⟨[.state s0, .state (s0.insert X tt)],
        [⟨.block [] (.assign (.x "r") (.v (.refS (.pV "a") ⟨"0"⟩)))⟩]⟩,
      .update (σ := s0) (by decide) rfl rfl ?_ ?_,
      ⟨[.state s0, .state (s0.insert X tt), .state (d0.insert X tt)], [⟨.block [] .unit⟩]⟩,
      .update (σ := s0.insert X tt) ?_ rfl rfl ?_ hw,
      _,
      .silent (σ := d0.insert X tt) hw rfl rfl ?_,
      rfl
    ⟩
    · refine mem_eval_self (by simp [nextExp]) ?_
      simp only [evalBase]
      exact ⟨X, ⟨by rcases hX with rfl | rfl <;> decide, by simp [RExp.declVars]⟩,
        by simp [RExp.rename]⟩
    · rcases hX with rfl | rfl <;> decide
    · rcases hX with rfl | rfl <;> decide
    · rw [eval_eq_nextExp _ _ (by simp)]
      simp only [nextExp]
      rw [← hi]; simp [evalBase]
    · rw [eval_eq_nextExp _ _ (by simp [RExp.unit])]; simp [nextExp, evalBase, RExp.unit]
  · intro _ _ _ h; cases h

/--
  (53) is false for `{ let x = true; r = RefS(a, 0) }`, although all variables are bound: rule (38) can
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
  | some h => exact dang_ne h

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
