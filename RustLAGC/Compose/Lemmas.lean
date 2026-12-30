import RustLAGC.Structures.Trace.Lemmas
import RustLAGC.Compose.Basic

open SymTrace

/-! ### Basic properties -/

theorem Step.wf {P : RProg} {c d : Config} (h : Step P c d) : wf d.sh := by
  cases h with
  | panic _ _ _ hw => exact hw
  | eval _ _ h | call _ _ h | ret _ _ h => obtain ⟨_, _, _, _, _, h⟩ := h; exact h

theorem Steps.wf {P : RProg} {c d : Config} (h : Steps P c d) (hc : wf c.sh)
    : wf d.sh := by
  cases h with
  | refl => exact hc
  | tail _ h => exact h.wf

theorem stepN_steps {P : RProg} {n : Nat} {c d : Config} (h : StepN P n c d)
    : Steps P c d := by
  induction n generalizing c with
  | zero => exact h ▸ .refl
  | succ n ih => obtain ⟨b, h1, h2⟩ := h; exact .head h1 (ih h2)

theorem steps_stepN {P : RProg} {c d : Config} (h : Steps P c d)
    : ∃ n, StepN P n c d := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head h _ ih => obtain ⟨n, ih⟩ := ih; exact ⟨n + 1, _, h, ih⟩

/-- Concrete states are unchanged by `fill`. -/
theorem ConcrMap.fill_of_isConcrete (ρ : ConcrMap) (σ : SymState) (h : σ.isConcrete)
    : ρ.fill σ = σ := by
  obtain ⟨l, hl⟩ := σ
  have key
      : ∀ l : AssocList LVar SVal,
          (∀ p ∈ l.toList, p.2 ≠ .sym) → l.mapVal ρ.fillVal = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x v t ih =>
        intro h
        simp only [AssocList.toList, List.mem_cons, forall_eq_or_imp] at h
        rw [AssocList.mapVal, ih h.2]
        cases v with
        | sym => exact absurd rfl h.1
        | val v => rfl
  have : l.mapVal ρ.fillVal = l := key l (by
    rintro ⟨x, v⟩ hm rfl
    simp at h
    exact h _ _ hm rfl)
  simp only [fill, this]

theorem SymState.beq_refl (σ : SymState) : (σ == σ) = true := by
  have : σ.extends σ := (SymState.extends_iff σ σ).mpr fun _ _ h => h
  show decide _ = true
  simp only [decide_eq_true_eq]
  have hd : σ.dom.all (fun x => x ∈ σ.dom) = true := List.all_eq_true.mpr fun x hx => decide_eq_true hx
  exact ⟨hd, hd, this⟩

theorem chop_singleton {sh : SymTrace} {σ : SymState} (hl : sh.last? = some σ)
    : chop sh (singleton σ) = some sh := by
  unfold SymTrace.last? at hl
  unfold chop SymTrace.singleton
  split at hl <;> simp_all [SymState.beq_refl]

theorem chop_states {sh : SymTrace} {σ σ' : SymState} (hl : sh.last? = some σ)
    : chop sh [.state σ, .state σ'] = some (sh ++ [.state σ']) := by
  unfold SymTrace.last? at hl
  unfold chop
  split at hl <;> simp_all [SymState.beq_refl]

theorem last_isConcrete {sh : SymTrace} {σ : SymState} (hw : wf sh)
    (hl : sh.last? = some σ)
    : σ.isConcrete := by
  have hs : sh.symb = [] := by
    simp only [_root_.wf, SymTrace.isConcrete, Bool.decide_and, Bool.and_eq_true,
      decide_eq_true_eq, List.isEmpty_iff]
      at hw
    exact hw.1.2
  have hm : σ ∈ sh.states := by
    unfold SymTrace.last? at hl
    split at hl <;> cases hl <;> rename_i hg
    all_goals
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hg
      clear hw hs hg
      induction ys with
      | nil => simp
      | cons y ys ih => cases y <;> simp only [List.cons_append, SymTrace.states, List.mem_cons,
          List.mem_append] <;> tauto
  rw [SymTrace.symb_eq_flatMap, List.flatMap_eq_nil_iff] at hs
  simp only [SymState.isConcrete, List.isEmpty_iff]
  exact hs σ hm

/-- `ρ = ∅` concretizes every concrete state. -/
theorem ConcrMap.empty_isFor {σ : SymState} (h : σ.isConcrete)
    : ConcrMap.empty.isFor σ := by
  have hs : σ.symb = [] := by simpa only [SymState.isConcrete, List.isEmpty_iff] using h
  simp only [ConcrMap.isFor, hs, List.all_nil, true_and, decide_eq_true_eq,
    List.all_eq_true]
  intro x _
  have : σ.find? x ≠ some .sym := fun hf => by
    have := (SymState.find_noDups σ x .sym).mp hf
    have : x ∈ σ.symb := by simpa using this
    rw [hs] at this; cases this
  have hb : (σ.find? x == some SVal.sym) = false := by simpa only [beq_eq_false_iff_ne] using this
  rw [hb]; rfl

theorem RExp.normalize_v (v : Val) : (RExp.v v).normalize = .v v := by simp

/-- Normalization can be ignored for expressions that are already normalized. -/
theorem mem_eval_normalize {σ : SymState} {e : RExp} {used : Used} {c : ContTr}
    (hn : e.normalize = e) (h : c ∈ eval σ e used)
    : c ∈ eval σ e.normalize used := by rwa [hn]

/-! ### Derived rules, one per kind of local step (Heidler's "δ-system") -/

/-- Steps that neither change the state nor emit an event: variables, operators, `if`, loops, ... -/
theorem Step.silent {P : RProg} {sh : SymTrace} {σ : SymState} {e : RExp} {m : ContMarker}
    {k} (hw : _root_.wf sh) (hl : sh.last? = some σ) (hr : sh.running)
    (h : (singleton σ, m) ∈ _root_.eval σ e.normalize (Config.used ⟨sh, ⟨e⟩ :: k⟩))
    : Step P ⟨sh, ⟨e⟩ :: k⟩ ⟨sh, m :: k⟩ := by
  have hc := last_isConcrete hw hl
  refine .eval hl hr ⟨_, .empty, h, ?_, ?_, hw⟩
  · simpa [-ConcrMap.isFor] using ConcrMap.empty_isFor hc
  · simpa [ConcrMap.fillTrace, ConcrMap.fillElem, ConcrMap.fill_of_isConcrete _ _ hc]
      using chop_singleton hl

/-- Steps that change the state: assignments, declarations, matches. -/
theorem Step.update {P : RProg} {sh : SymTrace} {σ σ' : SymState} {e : RExp}
    {m : ContMarker} {k} (hw : _root_.wf sh) (hl : sh.last? = some σ) (hr : sh.running)
    (h
      : ([.state σ, .state σ'], m)
        ∈ _root_.eval σ e.normalize (Config.used ⟨sh, ⟨e⟩ :: k⟩))
    (hw' : _root_.wf (sh ++ [.state σ']))
    : Step P ⟨sh, ⟨e⟩ :: k⟩ ⟨sh ++ [.state σ'], m :: k⟩ := by
  have hc := last_isConcrete hw hl
  have hc' : σ'.isConcrete := last_isConcrete hw' (by simp)
  refine .eval hl hr ⟨_, .empty, h, ?_, ?_, hw'⟩
  · simpa [-ConcrMap.isFor] using And.intro (ConcrMap.empty_isFor hc) (ConcrMap.empty_isFor hc')
  · simpa [ConcrMap.fillTrace, ConcrMap.fillElem, ConcrMap.fill_of_isConcrete _ _ hc,
      ConcrMap.fill_of_isConcrete _ _ hc'] using chop_states hl

/-- For the examples: removes `RExp.normalize` from an expression that is already normalized. -/
macro "normalized_eval" : tactic =>
  `(tactic|
    refine mem_eval_normalize (by simp [RExp.normalize, RStmt.normalize, RExp.unit]) ?_)

/-- After a return, rule (52) is the only one that can apply on top of the caller. -/
theorem not_running_of_returned {sh : SymTrace} {v : Val} (h : sh.returned? = some v)
    : sh.running = false := by
  unfold SymTrace.returned? at h; unfold SymTrace.running
  split at h <;> simp_all

theorem chop_event {sh sh' : SymTrace} {σ σ' : SymState} {ev : EventMarker}
    (h : chop sh [.event σ ev σ'] = some sh')
    : ∃ ys : SymTrace,
        SymTrace.events ys = SymTrace.events sh ∧ sh' = ys ++ [.event σ ev σ'] := by
  unfold chop at h
  split at h
  · cases ‹_ :: _ = _›
  · cases ‹_ :: _ = _›
  · rename_i hg heq
    cases heq
    split at h <;> cases h
    obtain ⟨zs, rfl⟩ := List.getLast?_eq_some_iff.mp hg
    exact ⟨zs, by simp [SymTrace.events], by simp⟩
  · rename_i heq
    cases heq
    split at h <;> cases h
    exact ⟨sh, rfl, rfl⟩
  · cases h

/-- Rule (51) only applies right after an invocation. -/
theorem Extend.invoked {sh sh' : SymTrace} {σ : SymState} {foo : RFunc} {used : Used}
    {m : ContMarker}
    (h : Extend sh (evalFn σ foo used) sh' m)
    : ∃ f i vs, (SymTrace.events sh).getLast? = some (.invEv f i vs) := by
  obtain ⟨τ, ρ, ⟨i, Xs, _, _, _, _, hτ⟩, _, hc, hw⟩ := h
  obtain ⟨rfl, _⟩ := Prod.mk.inj hτ
  obtain ⟨ys, hy, rfl⟩ := chop_event hc
  have hr : (SymTrace.events ys.reverse).head? = (SymTrace.events ys).getLast? := by
    simp only [SymTrace.events, List.filterMap_reverse, List.head?_reverse]
  have hw := (decide_eq_true_eq.mp hw).2
  rw [List.reverse_append] at hw
  have hw : wfEv (ρ.applyOnEvent (.invREvX foo.iden i Xs)) ys.reverse = true :=
    (decide_eq_true_eq.mp hw).2.1
  simp only [EventMarker.invREvX, ConcrMap.applyOnEvent, wfEv, hr] at hw
  rw [← hy]
  cases hg : (SymTrace.events ys).getLast? with
  | none => rw [hg] at hw; cases hw
  | some ev =>
      rw [hg] at hw
      cases ev with
      | invEv f i vs => exact ⟨f, i, vs, rfl⟩
      | _ => cases hw

/--
  A single value is final, unless a call is still pending. After a panic, only `()` is final: see
  `Step.panic`. The call stack is not normalized, so the value can also be a tuple or an array expression
  such as `[1, 2]`.
-/
theorem final_of_normalize {P : RProg} {sh : SymTrace} {e : RExp} {v : Val}
    (he : e.normalize = .v v)
    (h : ∀ f i vs, (SymTrace.events sh).getLast? ≠ some (.invEv f i vs))
    (hp : (SymTrace.events sh).getLast? = some .panicEv → e = .unit)
    : Final P ⟨sh, [⟨e⟩]⟩ := by
  intro d hs
  cases hs with
  | eval _ _ h' =>
      obtain ⟨_, _, hm, _⟩ := h'
      rw [he, eval_of_nextExp_self _ _ id (by simp [nextExp])] at hm
      exact hm
  | call _ _ h' => obtain ⟨f, i, vs, h'⟩ := h'.invoked; exact h f i vs h'
  | panic _ hp' hk => exact hk (by rw [hp hp'])

/-- `final_of_normalize` for an expression that is a value. -/
theorem final_value {P : RProg} {sh : SymTrace} {v : Val}
    (h : ∀ f i vs, (SymTrace.events sh).getLast? ≠ some (.invEv f i vs))
    (hp : (SymTrace.events sh).getLast? = some .panicEv → v = .tuple [])
    : Final P ⟨sh, [⟨.v v⟩]⟩ :=
  final_of_normalize (RExp.normalize_v v) h fun h' => by rw [hp h']; rfl

section Examples

/-- `fn id(n) { return n; () }` -/
private abbrev fnId : RFunc := .func "id" ["n"] (.block [.expr (.ret (.x "n"))] .unit)

private abbrev P : RProg := .prog [fnId] (.func "main" [] .unit)

private abbrev σ0 := SymState.empty
private abbrev σ1 := σ0.insert "X" (.val (.z 3))
private abbrev σ2 := σ0.insert "Y" (.val (.z 3))
private abbrev i0 : CId := ⟨0⟩
private abbrev tInv : _root_.TraceElem := .event σ0 (.invEv "id" i0 [.z 3]) σ0
private abbrev tInvR : _root_.TraceElem := .event σ0 (.invREv "id" i0 [.val (.z 3)]) σ1
private abbrev tRet : _root_.TraceElem := .event σ0 (.retEv (.z 3)) σ0
private abbrev tComp : _root_.TraceElem := .event σ0 (.compREv i0 (.val (.z 3))) σ2
private abbrev tCall : SymTrace := [tInv, tInvR, .state σ1, tRet, tComp, .state σ0]

-- Example 3.14: `!b` evaluates to `tt` in two steps
private theorem notB
    : StepN P 2 (.init (σ0.insert "b" (.val (.b false))) (.not (.x "b")))
        ⟨singleton (σ0.insert "b" (.val (.b false))), [⟨.v (.b true)⟩]⟩ := by
  refine ⟨
    ⟨_, [⟨.not (.v (.b false))⟩]⟩,
    .silent (by decide) rfl (by decide) ?_,
    _,
    .silent (by decide) rfl (by decide) ?_,
    rfl
  ⟩
  · normalized_eval
    rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  · normalized_eval
    rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]

-- Why `normalize`: after `b` has been read, the tuple expression `(ff, 1)` becomes a value, so that its
-- first element can be read
private theorem tupleB
    : StepN P 2
        (.init (σ0.insert "b" (.val (.b false)))
          (.tplField (.tuple [.x "b", .v (.z 1)]) 0))
        ⟨singleton (σ0.insert "b" (.val (.b false))), [⟨.v (.b false)⟩]⟩ := by
  refine ⟨
    ⟨_, [⟨.tplField (.tuple [.v (.b false), .v (.z 1)]) 0⟩]⟩,
    .silent (by decide) rfl (by decide) ?_,
    _,
    .silent (by decide) rfl (by decide) ?_,
    rfl
  ⟩
  · have h : (RExp.tplField (.tuple [.x "b", .v (.z 1)]) 0).normalize
        = .tplField (.tuple [.x "b", .v (.z 1)]) 0 := by simp [RExp.normalize, RExp.asValue]
    rw [h, eval_eq_nextExp _ _ (by simp)]
    simp [nextExp, splitExprList, evalBase]
  · have h : (RExp.tplField (.tuple [.v (.b false), .v (.z 1)]) 0).normalize
        = .tplField (.v (.tuple [.b false, .z 1])) 0 := by simp [RExp.normalize, RExp.asValue]
    rw [h, eval_eq_nextExp _ _ (by simp)]
    simp [nextExp, evalBase]

-- The array expression `[1, 2]` is final, as it is a value after normalization
example : Final P ⟨singleton σ0, [⟨.arr [.v (.z 1), .v (.z 2)]⟩]⟩ :=
  final_of_normalize
    (v := .arr [.z 1, .z 2])
    (by simp [RExp.normalize, RExp.asValue])
    (by intro _ _ _ h; cases h)
    (by intro h; cases h)

-- Rules (50) to (52) together: `id(3)` evaluates to `3` in nine steps. The parameter and the variable for
-- the result are dropped again
private theorem callId
    : StepN P 9 (.init σ0 (.call "id" [.v (.z 3)])) ⟨tCall, [⟨.v (.z 3)⟩]⟩ := by
  have hw : ∀ n ≤ 7, wf (tCall.take n) := by decide
  let e (e : RExp) : RExp := .block [] (.block [.expr (.ret e)] .unit) ["X"]
  refine ⟨
    ⟨tCall.take 1, [⟨.get i0⟩]⟩,
    .eval rfl (by decide) ⟨[tInv], .empty, ?_, by decide, rfl, by decide⟩,
    ⟨tCall.take 2, [⟨e (.x "X")⟩, ⟨.get i0⟩]⟩,
    .call (foo := fnId) rfl (by simp)
      ⟨
        invREvX σ0 "id" i0 ["X"],
        ⟨[("X", .z 3)].toAssocList, by decide⟩,
        ⟨
          i0,
          ["X"],
          by decide,
          by decide,
          by decide,
          by simp [RExp.declVars, RExp.unit]; decide,
          by simp [e, RExp.rename, RStmt.rename, RExp.unit]
        ⟩,
        by decide,
        rfl,
        hw 2 (by omega)
      ⟩,
    ⟨tCall.take 2, [⟨e (.v (.z 3))⟩, ⟨.get i0⟩]⟩,
    .silent (hw 2 (by omega)) rfl rfl ?_,
    ⟨tCall.take 3, [⟨.block [] (.ret (.v (.z 3))) ["X"]⟩, ⟨.get i0⟩]⟩,
    .update (σ := σ1) (σ' := σ1) (hw 2 (by omega)) rfl rfl ?_ (hw 3 (by omega)),
    ⟨tCall.take 3 ++ [.state σ0], [⟨.ret (.v (.z 3))⟩, ⟨.get i0⟩]⟩,
    .update (σ := σ1) (σ' := σ0) (hw 3 (by omega)) rfl rfl ?_ (by decide),
    ⟨tCall.take 4, [⟨.unit⟩, ⟨.get i0⟩]⟩,
    .eval rfl rfl ⟨[tRet], .empty, ?_, by decide, rfl, hw 4 (by omega)⟩,
    ⟨tCall.take 5, [⟨.block [] (.x "Y") ["Y"]⟩]⟩,
    .ret rfl rfl
      ⟨
        compREvX σ0 i0 "Y",
        ⟨[("Y", .z 3)].toAssocList, by decide⟩,
        ?_,
        by decide,
        rfl,
        hw 5 (by omega)
      ⟩,
    ⟨tCall.take 5, [⟨.block [] (.v (.z 3)) ["Y"]⟩]⟩,
    .silent (hw 5 (by omega)) rfl rfl ?_,
    _,
    .update (σ := σ2) (σ' := σ0) (hw 5 (by omega)) rfl rfl ?_ (by decide),
    rfl
  ⟩
  · normalized_eval
    rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  · refine mem_eval_normalize (by simp [e, RExp.normalize, RStmt.normalize, RExp.unit]) ?_
    rw [eval_eq_nextExp _ _ (by simp [e, RExp.unit])]; simp [e, nextExp, evalBase]
  · refine mem_eval_normalize (by simp [e, RExp.normalize, RStmt.normalize, RExp.unit]) ?_
    rw [eval_eq_nextExp _ _ (by simp [e, RExp.unit])]; simp [e, nextExp, evalBase]
  · normalized_eval
    rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  · normalized_eval
    rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  · normalized_eval
    rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]; decide
  · normalized_eval
    rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  · normalized_eval
    rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]

-- The two results above are therefore elements of `Tr`
example
    : singleton (σ0.insert "b" (.val (.b false)))
      ∈ Tr P (.not (.x "b")) (σ0.insert "b" (.val (.b false))) := by
  refine ⟨[⟨.v (.b true)⟩], stepN_steps notB, final_value ?_ ?_⟩
  · intro _ _ _ h; cases h
  · intro h; cases h

example : tCall ∈ Tr P (.call "id" [.v (.z 3)]) σ0 := by
  refine ⟨[⟨.v (.z 3)⟩], stepN_steps callId, final_value ?_ ?_⟩
  · intro _ _ _ h; cases h
  · intro h; cases h

-- Why `fill`: with `applyOnTrace` the reaction to `id(3)` cannot be joined to the invocation
example
    : chop [tInv]
        ((⟨[("X", .z 3)].toAssocList, by decide⟩ : ConcrMap).applyOnTrace
          (invREvX σ0 "id" i0 ["X"]))
      = none :=
  rfl

-- Why `running`: `wf` alone accepts a second return, and a silent step after a panic
example : (chop [tRet] (SymTrace.retEv σ0 (.z 4))).map wf = some true := by decide
example : (chop [.event σ0 .panicEv σ0] (singleton σ0)).map wf = some true := by decide

end Examples
