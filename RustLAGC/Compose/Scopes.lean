import RustLAGC.Compose.StepLemmas
import RustLAGC.Eval.Normalize

/-!
  The invariant for Lemma 3.23, (56): the state contains exactly the variables that were there at the
  start and those in the scopes of the open blocks on the call stack (`Scoped`). Every step keeps it
  (`Scoped.step`).
-/

open SymTrace

/-! ### The variables in the state -/

/--
  `σ` contains exactly the variables in `D₀` and in the scopes `G`, and no variable is in two of them. As
  the alternatives of a pattern use the same variables, a name can occur several times in one scope.
-/
structure Covers (D₀ : List LVar) (σ : SymState) (G : List (List LVar)) : Prop where
  dom : ∀ x, x ∈ σ.dom ↔ x ∈ D₀ ∨ ∃ g ∈ G, x ∈ g
  start : ∀ g ∈ G, ∀ x ∈ g, x ∉ D₀
  disj : G.Pairwise fun g h => ∀ x ∈ g, x ∉ h

theorem Covers.addScope_iff {D₀ : List LVar} {σ : SymState} {A B : List (List LVar)}
    {xs : List LVar}
    : Covers D₀ σ (A ++ addScope xs [] ++ B) ↔ Covers D₀ σ (A ++ xs :: B) := by
  by_cases h : xs = []
  · subst h
    simp only [addScope_nil, List.append_nil]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      simp only [List.mem_append, List.mem_cons, List.pairwise_append, List.pairwise_cons]
        at h1 h2 h3 <;>
      refine ⟨?_, ?_, ?_⟩ <;>
      simp only [List.mem_append, List.mem_cons, List.pairwise_append, List.pairwise_cons] <;>
      grind
  · simp [addScope, h]

/-- The scope `xs` is replaced by `zs`, whose variables are fresh or already in `xs`. -/
theorem Covers.replace {D₀ : List LVar} {σ σ' : SymState} {A B : List (List LVar)}
    {xs zs : List LVar} (h : Covers D₀ σ (A ++ addScope xs [] ++ B))
    (hd : ∀ x, x ∈ σ'.dom ↔ x ∈ σ.dom ∧ x ∉ xs ∨ x ∈ zs)
    (hf : ∀ z ∈ zs, z ∈ xs ∨ z ∉ σ.dom)
    : Covers D₀ σ' (A ++ addScope zs [] ++ B) := by
  rw [Covers.addScope_iff] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  simp only [List.mem_append, List.mem_cons, List.pairwise_append, List.pairwise_cons]
    at h1 h2 h3
  refine ⟨fun x => ?_, ?_, ?_⟩
  · rw [hd, h1]
    simp only [List.mem_append, List.mem_cons]
    grind
  · simp only [List.mem_append, List.mem_cons]
    grind
  · simp only [List.mem_cons, List.pairwise_append, List.pairwise_cons]
    grind

theorem Covers.of_dom {D₀ : List LVar} {σ σ' : SymState} {G : List (List LVar)}
    (h : Covers D₀ σ G) (hd : σ'.dom = σ.dom)
    : Covers D₀ σ' G :=
  ⟨fun x => by rw [hd]; exact h.dom x, h.start, h.disj⟩

/-! ### Rules (50) and (52) -/

/-- The expression waits for the result of a call. -/
def Waits (m : ContMarker) : Prop := ∃ i, (decompose m.expr.normalize).1 = .get i

/-- The last event is an invocation. -/
def SymTrace.invoked (sh : SymTrace) : Prop :=
  ∃ f i vs, sh.events.getLast? = some (.invEv f i vs)

/-- The last event is a return. -/
def SymTrace.returned (sh : SymTrace) : Prop := ∃ v, sh.events.getLast? = some (.retEv v)

theorem SymTrace.invoked.not_returned {sh : SymTrace} (h : sh.invoked)
    : ¬ sh.returned := by
  obtain ⟨_, _, _, h⟩ := h
  rintro ⟨_, h'⟩
  rw [h] at h'; cases h'

theorem last?_event (sh : SymTrace) (σ σ' : SymState) (ev : EventMarker)
    : SymTrace.last? (sh ++ [.event σ ev σ']) = some σ' := by simp

/--
  Rules (50) and (52): `e` with the scopes `Y` takes a step to `m` with the scopes `Y'`; `R` are the
  scopes of the rest of the call stack.
-/
theorem Extend.scopes {D₀ : List LVar} {sh sh' : SymTrace} {σ : SymState} {e : RExp}
    {m : ContMarker} {used : Used} {Y R : List (List LVar)} (hw : wf sh)
    (hl : sh.last? = some σ) (he : Live RExp.isValue D₀ (.e e) Y)
    (hc : Covers D₀ σ (Y ++ R)) (h : Extend sh (eval σ e.normalize used) sh' m)
    : ∃ σ' Y',
        sh'.last? = some σ'
        ∧ Live RExp.isValue D₀ (.e m.expr) Y'
        ∧ Covers D₀ σ' (Y' ++ R)
        ∧ (sh'.events = sh.events ∧ ¬ Waits ⟨e⟩
            ∨ sh'.invoked ∧ Waits m
            ∨ sh'.returned ∧ Y' = []
            ∨ ¬ sh'.invoked ∧ ¬ sh'.returned) := by
  obtain ⟨τ, ρ, hm, hρ, hs, hw'⟩ := h
  obtain ⟨m⟩ := m
  rw [mem_eval_iff] at hm
  obtain ⟨m₀, hm, rfl⟩ := hm
  have hcon := last_isConcrete hw hl
  have hf := ρ.applyOnState_of_isConcrete σ hcon
  obtain ⟨D', Y1, Y2, h1, rfl, hD, hlv, hplug⟩ := (Live.normalize he).decompose
  have hplug := hplug e.normalize_isNormalized'
  have hD' : ∀ x ∈ D', x ∈ σ.dom := fun x hx => by
    rw [hc.dom]
    rcases hD x hx with h | ⟨g, hg, h⟩
    · exact .inl h
    · exact .inr ⟨g, by simp [hg], h⟩
  have hY : ∀ g ∈ Y2, ∀ x ∈ g, x ∈ σ.dom := fun g hg x hx => by
    rw [hc.dom]; exact .inr ⟨g, by simp [hg], hx⟩
  have hin : Inert (decompose e.normalize).1 → Y2 = [] ∧ τ = .singleton σ := by
    intro hi
    have h1 := h1 RExp.isValue
    generalize (decompose e.normalize).1 = r at *
    cases r <;> try (cases hi; done)
    · cases h1; cases hm; exact ⟨rfl, rfl⟩
    · cases hm
    · cases hm
  have hget : Waits ⟨e⟩ → ∃ i X, τ = SymTrace.compREvX σ i X := by
    rintro ⟨i, hi⟩
    dsimp only at hi
    rw [hi] at hm
    obtain ⟨X, _, hm⟩ := hm
    exact ⟨i, X, (Prod.mk.inj hm).1.symm⟩
  have hev : ∀ {ev : EventMarker} {σ' : SymState},
      (sh.base ++ [.event σ ev σ'] : SymTrace).events.getLast? = some ev := by simp
  cases evalBase_effect h1 hD' hY hm with
  | silent h =>
      simp only [ConcrMap.applyOnTrace, SymTrace.singleton, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf, chop_singleton_iff hl]
        at hs
      subst hs
      refine ⟨σ, _, hl, hplug _ _ h fun hi => (hin hi).1, hc, .inl ⟨rfl, fun hg => ?_⟩⟩
      obtain ⟨i, X, h⟩ := hget hg
      cases h
  | @update _ zs xs τ' hY h hd hf' =>
      subst hY
      simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf, chop_states_iff hl]
        at hs
      subst hs
      rw [List.append_assoc, ← List.append_assoc] at hc
      refine ⟨
        ρ.applyOnState τ',
        _,
        by simp,
        hplug _ _ h fun hi => absurd (hin hi).2 (by simp),
        (hc.replace hd hf').of_dom (ρ.dom_applyOnState τ'),
        .inl ⟨by simp, fun hg => ?_⟩
      ⟩
      obtain ⟨i, X, h⟩ := hget hg
      cases h
  | panic hY h =>
      subst hY
      simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf, ConcrMap.applyOnEvent, chop_event_iff hl]
        at hs
      subst hs
      refine ⟨σ, _, by simp, hplug _ _ h fun _ => rfl, hc, .inr (.inr (.inr ⟨?_, ?_⟩))⟩
      · rintro ⟨_, _, _, h⟩; rw [hev] at h; cases h
      · rintro ⟨_, h⟩; rw [hev] at h; cases h
  | inv hY hr =>
      subst hY
      simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf, ConcrMap.applyOnEvent, chop_event_iff hl]
        at hs
      subst hs
      exact ⟨
        σ,
        _,
        by simp,
        hplug _ _ (fun _ => .get) fun _ => rfl,
        hc,
        .inr (.inl ⟨⟨_, _, _, hev⟩, _, decompose_normalize_get (by rw [hr]; exact id) _⟩)
      ⟩
  | ret hY hr h =>
      subst hY
      simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf, ConcrMap.applyOnEvent, chop_event_iff hl]
        at hs
      subst hs
      exact ⟨
        σ,
        _,
        by simp,
        hplug _ _ h fun _ => rfl,
        hc,
        .inr (.inr (.inl ⟨⟨_, hev⟩, by rw [hlv hr]; rfl⟩))
      ⟩
  | @comp _ X _ hY hr hX h =>
      subst hY
      obtain ⟨v, _, rfl⟩ := compR_elim hl hcon hX hρ hs hw'
      rw [List.append_assoc, ← List.append_assoc] at hc
      refine ⟨
        _,
        _,
        last?_event ..,
        hplug _ _ h fun hi => absurd (hin hi).2 (by simp [SymTrace.compREvX]),
        Covers.replace (xs := []) hc (fun x => ?_) (fun z hz => ?_),
        .inr (.inr (.inr ⟨?_, ?_⟩))
      ⟩
      · rw [SymState.dom_insert]
        simp only [List.not_mem_nil, not_false_eq_true, and_true, List.mem_singleton]
        exact or_comm
      · obtain rfl := List.mem_singleton.mp hz; exact .inr hX
      · rintro ⟨_, _, _, h⟩; rw [hev] at h; cases h
      · rintro ⟨_, h⟩; rw [hev] at h; cases h

/-! ### Rule (51) -/

theorem SymState.dom_insertAll {x : LVar} {Xs : List LVar} {vs : List Val} {σ : SymState}
    (hl : Xs.length = vs.length)
    : x ∈ (σ.insertAll Xs vs).dom ↔ x ∈ σ.dom ∨ x ∈ Xs := by
  induction Xs generalizing vs σ with
  | nil => simp [insertAll]
  | cons X Xs ih =>
      cases vs with
      | nil => simp at hl
      | cons v vs =>
          have : σ.insertAll (X :: Xs) (v :: vs) = (σ.insert X (.val v)).insertAll Xs vs := rfl
          rw [this, ih (by simpa using hl), SymState.dom_insert, List.mem_cons]
          grind

theorem renVar_zip_mem {xs Xs : List LVar} (hl : Xs.length = xs.length)
    (hX : ∀ X ∈ Xs, X ∉ xs) {u : LVar} (hu : u ∈ xs)
    : renVar (xs.zip Xs) u ∈ Xs := by
  have fix : ∀ (l : List (LVar × LVar)) w, (∀ q ∈ l, q.1 ≠ w) → renVar l w = w := by
    intro l w h
    induction l with
    | nil => rfl
    | cons q l ih =>
        have h1 : renVar (q :: l) w = renVar l (if w = q.1 then q.2 else w) := by simp [renVar]
        rw [h1, ite_eq_right (h q (by simp)).symm]
        exact ih fun q hq => h q (by simp [hq])
  induction xs generalizing Xs u with
  | nil => cases hu
  | cons x xs ih =>
      cases Xs with
      | nil => simp at hl
      | cons X Xs =>
          have h1 : renVar ((x :: xs).zip (X :: Xs)) u
              = renVar (xs.zip Xs) (if u = x then X else u) := by simp [renVar]
          rw [h1]
          split
          · rw [fix _ _ fun q hq h => hX X (by simp) (by simp [← h, mem_zip_fst hq])]
            simp
          · exact List.mem_cons_of_mem _ (ih (by simpa using hl)
              (fun Y hY h => hX Y (by simp [hY]) (by simp [h]))
              ((List.mem_cons.mp hu).resolve_left ‹_›))

/-! ### Panics -/

theorem Live.mem_openScopes {p D s Y} (h : Live p D s Y) {x : LVar}
    : x ∈ s.openScopes ↔ ∃ g ∈ Y, x ∈ g := by
  induction h
  <;> simp_all [Syn.openScopes, RExp.openScopes, mem_addScope, or_and_right, exists_or,
        or_comm]

theorem mem_openScopes {D : List LVar} {k : List ContMarker}
    {Ys : List (List (List LVar))}
    (h : List.Forall₂ (fun m Y => Live RExp.isValue D (.e m.expr) Y) k Ys) {x : LVar}
    : x ∈ openScopes k ↔ ∃ g ∈ Ys.flatten, x ∈ g := by
  induction h with
  | nil => simp [openScopes]
  | cons h _ ih =>
      have h := h.mem_openScopes (x := x)
      simp only [openScopes, Syn.openScopes] at h ih ⊢
      rw [List.flatMap_cons, List.mem_append, h, ih]
      simp only [List.flatten_cons, List.mem_append, or_and_right, exists_or]

/-! ### The invariant -/

/--
  The invariant. `Ys` are the scopes of the open blocks of each expression on the call stack.

  All expressions but the first one wait for a call. The first one does so after an invocation, and after
  a return it has no open blocks, because rule (52) removes it.
-/
def Scoped (D₀ : List LVar) (c : Config) : Prop :=
  ∃ σ Ys,
    wf c.sh
    ∧ c.sh.last? = some σ
    ∧ List.Forall₂ (fun m Y => Live RExp.isValue D₀ (.e m.expr) Y) c.k Ys
    ∧ Covers D₀ σ Ys.flatten
    ∧ (∀ m ∈ c.k.tail, Waits m)
    ∧ (c.sh.invoked → ∀ m ∈ c.k, Waits m)
    ∧ (c.sh.returned → ∀ Y ∈ Ys.head?, Y = [])

theorem Scoped.init {σ : SymState} {e : RExp} (hc : σ.isConcrete) (he : e.varsBound σ.dom)
    (hs : e.isSource)
    : Scoped σ.dom (.init σ e) := by
  refine ⟨
    σ,
    [[]],
    ?_,
    rfl,
    .cons ((Plain.of_source he hs).live _) .nil,
    ⟨by simp, by simp, by simp⟩,
    by simp [Config.init],
    ?_,
    by simp
  ⟩
  · exact wf_iff.mpr ⟨by simpa [Config.init, TraceElem.ok] using hc, by simp [Config.init, wfBase]⟩
  · rintro ⟨_, _, _, h⟩; simp [Config.init] at h

theorem Scoped.step {P : RProg} {D₀ : List LVar} {c d : Config} (hP : P.wf)
    (h : Scoped D₀ c) (hs : Step P c d)
    : Scoped D₀ d := by
  obtain ⟨σ₀, Ys, hw, hl₀, hk, hc, ht, hi, hr⟩ := h
  have hw' := hs.wf
  cases hs with
  | @eval σ sh e k _ m hl hrun h =>
      obtain rfl := Option.some.inj (hl₀.symm.trans hl)
      cases hk with
      | @cons _ Y _ Ys he hk =>
          obtain ⟨σ', Y', hl', hm, hc', hev⟩ := h.scopes hw hl he hc
          have hni : ¬ sh.invoked := by
            rintro ⟨_, _, _, h⟩; unfold SymTrace.running at hrun; rw [h] at hrun; cases hrun
          have hnr : ¬ sh.returned := by
            rintro ⟨_, h⟩; unfold SymTrace.running at hrun; rw [h] at hrun; cases hrun
          refine ⟨σ', Y' :: Ys, hw', hl', .cons hm hk, hc', ht, fun h => ?_, fun h => ?_⟩
          · rcases hev with ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩
            · exact absurd (by unfold SymTrace.invoked at h ⊢; rwa [← h']) hni
            · exact List.forall_mem_cons.mpr ⟨h', ht⟩
            · exact (h.not_returned h').elim
            · exact absurd h h'
          · rcases hev with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩
            · exact absurd (by unfold SymTrace.returned at h ⊢; rwa [← h']) hnr
            · exact (h'.not_returned h).elim
            · simpa using h'
            · exact absurd h h'
  | @call σ foo sh k _ m hl hf h =>
      obtain rfl := Option.some.inj (hl₀.symm.trans hl)
      obtain ⟨τ, ρ, ⟨i, Xs, hlen, hX, hn, hXf, heq⟩, hρ, hs, _⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hlen : Xs.length = foo.par.length := by simpa using hlen
      have hX : ∀ X ∈ Xs, X ∉ σ₀.dom := by simpa [-SymState.dom] using hX
      obtain ⟨vs, hinv, hlv, rfl⟩ := invR_elim hl (last_isConcrete hw hl) hX hn hρ hs hw'
      have hev : (sh.base ++ [.event σ₀ (.invREv foo.iden i (vs.map .val)) (σ₀.insertAll Xs vs)]
          : SymTrace).events.getLast? = some (.invREv foo.iden i (vs.map .val)) := by simp
      have hb : foo.exp.varsBound foo.par := List.all_eq_true.mp hP.2.2.2.2.1 foo hf
      have hso : foo.exp.isSource := List.all_eq_true.mp hP.2.2.2.2.2 foo hf
      have hz : (foo.par.zip Xs).map Prod.snd = Xs := List.map_snd_zip (by omega)
      have hbody : Plain (Xs ++ D₀) (foo.exp.renameAll (foo.par.zip Xs)) := by
        obtain ⟨e₀, hs, h⟩ := Plain.of_source hb hso
        refine ⟨e₀, hs, h.renameAll_left _ (fun u _ hu => ?_) ?_ (by rwa [hz])⟩
        · exact List.mem_append_left _ (renVar_zip_mem hlen (fun X hX => (hXf X hX).1) hu)
        · rw [hz]
          exact fun X hX => ⟨by rintro u _ hu rfl; exact (hXf _ hX).1 hu, (hXf X hX).2.1⟩
      refine ⟨
        _,
        addScope Xs [] :: Ys,
        hw',
        last?_event ..,
        .cons (.block (hbody.live _)) hk,
        Covers.replace (A := []) (xs := []) hc (fun x => ?_) fun z hz => .inr (hX z hz),
        hi ⟨_, _, _, hinv⟩,
        ?_,
        ?_
      ⟩
      · rw [SymState.dom_insertAll hlv]; simp [-SymState.dom]
      · rintro ⟨_, _, _, h⟩; rw [hev] at h; cases h
      · rintro ⟨_, h⟩; rw [hev] at h; cases h
  | @ret σ v sh e k _ m top hl hrun h =>
      obtain rfl := Option.some.inj (hl₀.symm.trans hl)
      cases hk with
      | @cons _ Y₀ _ _ _ hk =>
          cases hk with
          | @cons _ Y _ Ys he hk =>
              obtain rfl : Y₀ = [] := hr ⟨v, returned_iff.mp hrun⟩ Y₀ (by simp)
              obtain ⟨σ', Y', hl', hm, hc', hev⟩ := h.scopes hw hl he hc
              have hwait := ht ⟨e⟩ (by simp)
              have ht : ∀ m ∈ k, Waits m := fun m hm => ht m (by simp [hm])
              refine ⟨
                σ',
                Y' :: Ys,
                hw',
                hl',
                .cons hm hk,
                hc',
                ht,
                fun h => ?_,
                fun h => ?_
              ⟩
              · rcases hev with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩
                · exact absurd hwait h'
                · exact List.forall_mem_cons.mpr ⟨h', ht⟩
                · exact (h.not_returned h').elim
                · exact absurd h h'
              · rcases hev with ⟨_, h'⟩ | ⟨h', _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩
                · exact absurd hwait h'
                · exact (h'.not_returned h).elim
                · simpa using h'
                · exact absurd h h'
  | @panic σ k sh hl hp _ _ =>
      obtain rfl := Option.some.inj (hl₀.symm.trans hl)
      have hev : (sh ++ [.state (σ₀.removeAll (openScopes k))] : SymTrace).events.getLast?
          = some .panicEv := by simpa using hp
      refine ⟨
        σ₀.removeAll (openScopes k),
        [[]],
        hw',
        by simp,
        .cons .v .nil,
        ⟨fun x => ?_, by simp, by simp⟩,
        by simp,
        ?_,
        by simp
      ⟩
      · rw [SymState.dom_removeAll, hc.dom, mem_openScopes hk]
        have := hc.start
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.not_mem_nil,
          false_and, exists_false, or_false]
        grind
      · rintro ⟨_, _, _, h⟩; rw [hev] at h; cases h

/-- If the evaluation ends with a single value, then only the initial variables are left. -/
theorem Scoped.dom_eq {D₀ : List LVar} {sh : SymTrace} {e : RExp} {v : Val}
    (h : Scoped D₀ ⟨sh, [⟨e⟩]⟩) (he : e.normalize = .v v)
    : ∃ σ, sh.last? = some σ ∧ ∀ x, x ∈ σ.dom ↔ x ∈ D₀ := by
  obtain ⟨σ, Ys, _, hl, hk, hc, _⟩ := h
  cases hk with
  | cons h1 h2 =>
      have h1 := Live.normalize h1
      simp only [Syn.normalize, he] at h1
      cases h1; cases h2
      exact ⟨σ, hl, fun x => by simpa [-SymState.dom] using hc.dom x⟩
