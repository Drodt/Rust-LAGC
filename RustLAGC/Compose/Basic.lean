import Mathlib.Logic.Relation
import RustLAGC.Eval.Lemmas
import RustLAGC.Structures.State.Lemmas
import RustLAGC.Structures.Trace.Lemmas
import RustLAGC.Wf.Basic

/-!
  Sketch: trace composition (Sec. 3.3) and global semantics (Sec. 3.4).

  Two deliberate deviations from the paper, both explained where they occur:
  `ConcrMap.fill` (concretization keeps the domain of a state) and `SymTrace.running`.
-/

open SymTrace

/-! ### Concretization -/

namespace ConcrMap

def fillVal (ρ : ConcrMap) (x : LVar) : SVal → SVal
  | .sym => match ρ.find? x with
    | some v => .val v
    | none => .sym
  | .val v => .val v

/--
  Replaces the symbolic values of `σ` by their values in `ρ`, without adding variables to `σ`.

  Def. 2.6 (`applyOnState`) adds all of `dom(ρ)` to *every* state. For `⟨σ⟩ ↷ compREv(i, X) ↷ σ[X ↦ *]`
  this puts `X` into the first state too, which then differs from `last(sh)`: the chop in rules (51)
  and (52) would never be defined.
-/
def fill (ρ : ConcrMap) (σ : SymState) : SymState :=
  ⟨σ.list.mapVal ρ.fillVal, σ.list.mapVal_preserves_noDups _ σ.noDups⟩

def fillElem (ρ : ConcrMap) : _root_.TraceElem → _root_.TraceElem
  | .state σ => .state (ρ.fill σ)
  | .event σ ev σ' => .event (ρ.fill σ) (ρ.applyOnEvent ev) (ρ.fill σ')

def fillTrace (ρ : ConcrMap) (τ : SymTrace) : SymTrace := τ.map ρ.fillElem

def empty : ConcrMap := ⟨.nil, by decide⟩

end ConcrMap

/-! ### Composition rules -/

/-- A configuration `sh, [k]`: the trace so far and the call stack (top first). -/
structure Config where
  sh : SymTrace
  k : List ContMarker

/-- The value returned by the last event, if that event is a return. -/
def SymTrace.returned? (sh : SymTrace) : Option Val :=
  match sh.events.getLast? with
  | some (.retEv v) => some v
  | _ => none

/--
  The top of the stack may continue: the last event is neither a return nor a panic.

  The paper relies on `wf` for this, but `wf` allows further steps after `retEv` (so the code after a
  `return` could still run, and even return again) and silent steps after `panicEv`.
-/
def SymTrace.running (sh : SymTrace) : Bool :=
  match sh.events.getLast? with
  | some (.retEv _) | some .panicEv => false
  | _ => true

/--
  The premises shared by rules (50) to (52): some `τ · K(m) ∈ T` is concretized by `ρ`, and
  `sh ∗∗ ρ(τ) = sh'` is defined and well-formed.
-/
def Extend (sh : SymTrace) (T : Set ContTr) (sh' : SymTrace) (m : ContMarker) : Prop :=
  ∃ (τ : SymTrace) (ρ : ConcrMap),
    (τ, m) ∈ T ∧ ρ.isForTr τ ∧ chop sh (ρ.fillTrace τ) = some sh' ∧ wf sh'

inductive Step (P : RProg) : Config → Config → Prop where
  /-- (50): evaluate the top of the stack. -/
  | eval (hl : sh.last? = some σ) (hr : sh.running) (h : Extend sh (eval σ e) sh' m)
    : Step P ⟨sh, ⟨e⟩ :: k⟩ ⟨sh', m :: k⟩
  /-- (51): start a function. `wf` makes sure that it has just been invoked. -/
  | call (hl : sh.last? = some σ) (hf : foo ∈ P.main :: P.foo) (h : Extend sh (evalFn σ foo) sh' m)
    : Step P ⟨sh, k⟩ ⟨sh', m :: k⟩
  /-- (52): the top has returned; drop it and let its caller read the value. -/
  | ret (hl : sh.last? = some σ) (hr : sh.returned? = some v) (h : Extend sh (eval σ e) sh' m)
    : Step P ⟨sh, top :: ⟨e⟩ :: k⟩ ⟨sh', m :: k⟩

/-! ### Global semantics -/

abbrev Steps (P : RProg) : Config → Config → Prop := Relation.ReflTransGen (Step P)

/-- Exactly `n` steps; for examples and for programs that do not terminate. -/
def StepN (P : RProg) : Nat → Config → Config → Prop
  | 0, c, d => c = d
  | n + 1, c, d => ∃ b, Step P c b ∧ StepN P n b d

def Final (P : RProg) (c : Config) : Prop := ∀ d, ¬Step P c d

def Config.init (σ : SymState) (e : RExp) : Config := ⟨singleton σ, [⟨e⟩]⟩

/-- Def. 3.13, finite traces: `sh ∈ Tr(e, σ)` for a maximal finite sequence of steps. -/
def Tr (P : RProg) (e : RExp) (σ : SymState) : Set SymTrace :=
  {sh | ∃ k, Steps P (.init σ e) ⟨sh, k⟩ ∧ Final P ⟨sh, k⟩}

/-- Def. 3.13, infinite case: an infinite run. Its trace is the limit of the `(r n).sh`. -/
def InfRun (P : RProg) (e : RExp) (σ : SymState) (r : Nat → Config) : Prop :=
  r 0 = .init σ e ∧ ∀ n, Step P (r n) (r (n + 1))

def RProg.Tr (P : RProg) : Set SymTrace := _root_.Tr P (.call P.main.iden []) SymState.empty

/-! ### Basic properties -/

theorem Step.wf {P : RProg} {c d : Config} (h : Step P c d) : wf d.sh := by
  cases h <;> (rename_i h; obtain ⟨_, _, _, _, _, h⟩ := h; exact h)

theorem Steps.wf {P : RProg} {c d : Config} (h : Steps P c d) (hc : wf c.sh) : wf d.sh := by
  cases h with
  | refl => exact hc
  | tail _ h => exact h.wf

theorem stepN_steps {P : RProg} {n : Nat} {c d : Config} (h : StepN P n c d) : Steps P c d := by
  induction n generalizing c with
  | zero => exact h ▸ .refl
  | succ n ih => obtain ⟨b, h1, h2⟩ := h; exact .head h1 (ih h2)

theorem steps_stepN {P : RProg} {c d : Config} (h : Steps P c d) : ∃ n, StepN P n c d := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head h _ ih => obtain ⟨n, ih⟩ := ih; exact ⟨n + 1, _, h, ih⟩

/-- Concrete states are unchanged by `fill`. -/
theorem ConcrMap.fill_of_isConcrete (ρ : ConcrMap) (σ : SymState) (h : σ.isConcrete) :
    ρ.fill σ = σ := by
  obtain ⟨l, hl⟩ := σ
  have key : ∀ l : AssocList LVar SVal, (∀ p ∈ l.toList, p.2 ≠ .sym) → l.mapVal ρ.fillVal = l := by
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

theorem chop_singleton {sh : SymTrace} {σ : SymState} (hl : sh.last? = some σ) :
    chop sh (singleton σ) = some sh := by
  unfold SymTrace.last? at hl
  unfold chop SymTrace.singleton
  split at hl <;> simp_all [SymState.beq_refl]

theorem chop_states {sh : SymTrace} {σ σ' : SymState} (hl : sh.last? = some σ) :
    chop sh [.state σ, .state σ'] = some (sh ++ [.state σ']) := by
  unfold SymTrace.last? at hl
  unfold chop
  split at hl <;> simp_all [SymState.beq_refl]

theorem last_isConcrete {sh : SymTrace} {σ : SymState} (hw : wf sh) (hl : sh.last? = some σ) :
    σ.isConcrete := by
  have hs : sh.symb = [] := by
    simp only [_root_.wf, SymTrace.isConcrete, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq,
      List.isEmpty_iff] at hw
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
theorem ConcrMap.empty_isFor {σ : SymState} (h : σ.isConcrete) : ConcrMap.empty.isFor σ := by
  have hs : σ.symb = [] := by simpa only [SymState.isConcrete, List.isEmpty_iff] using h
  simp only [ConcrMap.isFor, hs, List.all_nil, true_and, decide_eq_true_eq, List.all_eq_true]
  intro x _
  have : σ.find? x ≠ some .sym := fun hf => by
    have := (SymState.find_noDups σ x .sym).mp hf
    have : x ∈ σ.symb := by simpa using this
    rw [hs] at this; cases this
  have hb : (σ.find? x == some SVal.sym) = false := by simpa only [beq_eq_false_iff_ne] using this
  rw [hb]; rfl

/-! ### Derived rules, one per kind of local step (Heidler's "δ-system") -/

/-- Steps that neither change the state nor emit an event: variables, operators, `if`, loops, ... -/
theorem Step.silent {P : RProg} {sh : SymTrace} {σ : SymState} {e : RExp} {m : ContMarker} {k}
    (hw : _root_.wf sh) (hl : sh.last? = some σ) (hr : sh.running)
    (h : (singleton σ, m) ∈ _root_.eval σ e) : Step P ⟨sh, ⟨e⟩ :: k⟩ ⟨sh, m :: k⟩ := by
  have hc := last_isConcrete hw hl
  refine .eval hl hr ⟨_, .empty, h, ?_, ?_, hw⟩
  · simpa [-ConcrMap.isFor] using ConcrMap.empty_isFor hc
  · simpa [ConcrMap.fillTrace, ConcrMap.fillElem, ConcrMap.fill_of_isConcrete _ _ hc]
      using chop_singleton hl

/-- Steps that change the state: assignments, declarations, matches. -/
theorem Step.update {P : RProg} {sh : SymTrace} {σ σ' : SymState} {e : RExp} {m : ContMarker} {k}
    (hw : _root_.wf sh) (hl : sh.last? = some σ) (hr : sh.running)
    (h : ([.state σ, .state σ'], m) ∈ _root_.eval σ e) (hw' : _root_.wf (sh ++ [.state σ'])) :
    Step P ⟨sh, ⟨e⟩ :: k⟩ ⟨sh ++ [.state σ'], m :: k⟩ := by
  have hc := last_isConcrete hw hl
  have hc' : σ'.isConcrete := last_isConcrete hw' (by simp)
  refine .eval hl hr ⟨_, .empty, h, ?_, ?_, hw'⟩
  · simpa [-ConcrMap.isFor] using And.intro (ConcrMap.empty_isFor hc) (ConcrMap.empty_isFor hc')
  · simpa [ConcrMap.fillTrace, ConcrMap.fillElem, ConcrMap.fill_of_isConcrete _ _ hc,
      ConcrMap.fill_of_isConcrete _ _ hc'] using chop_states hl

/-- After a return, rule (52) is the only one that can apply on top of the caller. -/
theorem not_running_of_returned {sh : SymTrace} {v : Val} (h : sh.returned? = some v) :
    sh.running = false := by
  unfold SymTrace.returned? at h; unfold SymTrace.running
  split at h <;> simp_all

theorem chop_event {sh sh' : SymTrace} {σ σ' : SymState} {ev : EventMarker}
    (h : chop sh [.event σ ev σ'] = some sh') :
    ∃ ys : SymTrace, SymTrace.events ys = SymTrace.events sh ∧ sh' = ys ++ [.event σ ev σ'] := by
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
theorem Extend.invoked {sh sh' : SymTrace} {σ : SymState} {foo : RFunc} {m : ContMarker}
    (h : Extend sh (evalFn σ foo) sh' m) :
    ∃ f i vs, (SymTrace.events sh).getLast? = some (.invEv f i vs) := by
  obtain ⟨τ, ρ, ⟨i, Xs, _, _, _, hτ⟩, _, hc, hw⟩ := h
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

/-- A single value is final, unless a call or a return is still pending. -/
theorem final_value {P : RProg} {sh : SymTrace} {v : Val}
    (h : ∀ f i vs, (SymTrace.events sh).getLast? ≠ some (.invEv f i vs)) :
    Final P ⟨sh, [⟨.v v⟩]⟩ := by
  intro d hs
  cases hs with
  | eval _ _ h' =>
    obtain ⟨_, _, hm, _⟩ := h'
    rw [eval_of_nextExp_self _ _ id (by simp [nextExp])] at hm
    exact hm
  | call _ _ h' => obtain ⟨f, i, vs, h'⟩ := h'.invoked; exact h f i vs h'

section Examples

/-- `fn id(n) { return n; () }` -/
private abbrev fnId : RFunc := .func "id" ["n"] (.block [.expr (.ret (.x "n"))] .unit)
private abbrev P : RProg := .prog [fnId] (.func "main" [] .unit)

private abbrev σ0 := SymState.empty
private abbrev σ1 := σ0.insert "X" (.val (.z 3))
private abbrev σ2 := σ1.insert "Y" (.val (.z 3))
private abbrev i0 : CId := ⟨0⟩
private abbrev tInv : _root_.TraceElem := .event σ0 (.invEv "id" i0 [.z 3]) σ0
private abbrev tInvR : _root_.TraceElem := .event σ0 (.invREv "id" i0 [.val (.z 3)]) σ1
private abbrev tRet : _root_.TraceElem := .event σ1 (.retEv (.z 3)) σ1
private abbrev tComp : _root_.TraceElem := .event σ1 (.compREv i0 (.val (.z 3))) σ2

-- Example 3.14: `!b` evaluates to `tt` in two steps
private theorem notB : StepN P 2 (.init (σ0.insert "b" (.val (.b false))) (.not (.x "b")))
    ⟨singleton (σ0.insert "b" (.val (.b false))), [⟨.v (.b true)⟩]⟩ := by
  refine ⟨⟨_, [⟨.not (.v (.b false))⟩]⟩, .silent (by decide) rfl (by decide) ?_,
    _, .silent (by decide) rfl (by decide) ?_, rfl⟩
  · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]

-- Rules (50) to (52) together: `id(3)` evaluates to `3` in six steps
private theorem callId : StepN P 6 (.init σ0 (.call "id" [.v (.z 3)])) ⟨[tInv, tInvR, tRet, tComp], [⟨.v (.z 3)⟩]⟩ := by
  refine ⟨⟨[tInv], [⟨.get i0⟩]⟩, .eval rfl (by decide) ⟨[tInv], .empty, ?_, by decide, rfl, by decide⟩,
    ⟨[tInv, tInvR], [⟨.block [.expr (.ret (.x "X"))] .unit⟩, ⟨.get i0⟩]⟩,
      .call (foo := fnId) rfl (by simp) ⟨invREvX σ0 "id" i0 ["X"], ⟨[("X", .z 3)].toAssocList, by decide⟩,
        ⟨i0, ["X"], by decide, by decide, by decide, by simp [RExp.rename, RStmt.rename, RExp.unit]⟩, by decide, rfl, by decide⟩,
    ⟨[tInv, tInvR], [⟨.block [.expr (.ret (.v (.z 3)))] .unit⟩, ⟨.get i0⟩]⟩,
      .silent (by decide) rfl (by decide) ?_,
    ⟨[tInv, tInvR, tRet], [⟨.block [.expr .unit] .unit⟩, ⟨.get i0⟩]⟩,
      .eval rfl (by decide) ⟨[tRet], .empty, ?_, by decide, rfl, by decide⟩,
    ⟨[tInv, tInvR, tRet, tComp], [⟨.x "Y"⟩]⟩,
      .ret rfl rfl ⟨compREvX σ1 i0 "Y", ⟨[("Y", .z 3)].toAssocList, by decide⟩, ?_, by decide, rfl, by decide⟩,
    _, .silent (by decide) rfl (by decide) ?_, rfl⟩
  · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  · rw [eval_eq_nextExp _ _ (by simp [RExp.unit])]; simp [nextExp, evalBase]
  · rw [eval_eq_nextExp _ _ (by simp [RExp.unit])]; simp [nextExp, evalBase]
  · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]
  · rw [eval_eq_nextExp _ _ (by simp)]; simp [nextExp, evalBase]

-- The two results above are therefore elements of `Tr`
example : singleton (σ0.insert "b" (.val (.b false))) ∈
    Tr P (.not (.x "b")) (σ0.insert "b" (.val (.b false))) := by
  refine ⟨[⟨.v (.b true)⟩], stepN_steps notB, final_value ?_⟩
  intro _ _ _ h; cases h
example : [tInv, tInvR, tRet, tComp] ∈ Tr P (.call "id" [.v (.z 3)]) σ0 := by
  refine ⟨[⟨.v (.z 3)⟩], stepN_steps callId, final_value ?_⟩
  intro _ _ _ h; cases h

-- Why `fill`: with Def. 2.6 the reaction to `id(3)` cannot be joined to the invocation
example : chop [tInv] ((⟨[("X", .z 3)].toAssocList, by decide⟩ : ConcrMap).applyOnTrace
    (invREvX σ0 "id" i0 ["X"])) = none := rfl

-- Why `running`: `wf` alone accepts a second return, and a silent step after a panic
example : (chop [tRet] (SymTrace.retEv σ1 (.z 4))).map wf = some true := by decide
example : (chop [.event σ0 .panicEv σ0] (singleton σ0)).map wf = some true := by decide

end Examples
