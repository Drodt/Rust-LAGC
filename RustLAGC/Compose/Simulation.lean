import RustLAGC.Compose.LimTrace
import RustLAGC.Compose.StepLemmas

/-!
  The proof of the uniqueness half of Lemma 3.23, (54).

  Two configurations are similar (`Sim`) if they are equal up to names. Similar configurations either are
  both final, or both can take a step, and then all of their steps lead to similar configurations. So
  two maximal runs from the same configuration stay similar step by step, and have equal traces modulo
  renaming.
-/

open SymTrace

/-! ### From relations to renamings -/

/-- A relation between names extends to a permutation on every finite set of names. -/
theorem exists_perm {α : Type} [DecidableEq α] {R : α → α → Prop} (hR : Inj R)
    (L : List α)
    : ∃ f g : α → α,
        (∀ a, g (f a) = a) ∧ (∀ a, f (g a) = a) ∧ ∀ a ∈ L, ∀ b, R a b → f a = b := by
  induction L with
  | nil => exact ⟨id, id, fun _ => rfl, fun _ => rfl, by simp⟩
  | cons a L ih =>
      obtain ⟨f, g, h1, h2, h3⟩ := ih
      by_cases ha : ∃ b, R a b
      · obtain ⟨b, hb⟩ := ha
        -- swap `f a` and `b`
        let s : α → α := fun x => if x = f a then b else if x = b then f a else x
        have hs : ∀ x, s (s x) = x := by intro x; simp only [s]; grind
        refine ⟨fun x => s (f x), fun x => g (s x), by simp [hs, h1], by simp [hs, h2], ?_⟩
        intro x hx c hc
        by_cases hxa : x = a
        · subst hxa
          rw [hR.1 _ _ _ hc hb]; simp [s]
        · have hf := h3 x (by simpa [hxa] using hx) c hc
          have hcb : c ≠ b := fun e => hxa (hR.2 _ _ _ hc (e ▸ hb))
          have hca : c ≠ f a := by
            rintro rfl
            have := congrArg g hf
            rw [h1, h1] at this
            exact hxa this
          simp only [s, hf]; simp [hcb, hca]
      · refine ⟨f, g, h1, h2, fun x hx b hb => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd ⟨b, hb⟩ ha
        · exact h3 x hx b hb

theorem Renaming.bijective_of_inv {f g : LVar → LVar} {f' g' : BId → BId}
    {κ κ' : CId → CId} (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x)
    (h3 : ∀ x, g' (f' x) = x) (h4 : ∀ x, f' (g' x) = x) (h5 : ∀ x, κ' (κ x) = x)
    (h6 : ∀ x, κ (κ' x) = x)
    : (Renaming.mk f g f' g' κ κ').bijective :=
  ⟨
    fun x y h => by rw [← h1 x, ← h1 y]; exact congrArg g h,
    fun y => ⟨g y, h2 y⟩,
    fun x y h => by rw [← h3 x, ← h3 y]; exact congrArg g' h,
    fun y => ⟨g' y, h4 y⟩,
    h1,
    h3,
    fun x y h => by rw [← h5 x, ← h5 y]; exact congrArg κ' h,
    fun y => ⟨κ' y, h6 y⟩,
    h5
  ⟩

theorem Renaming.call_inv {r : Renaming} (h : r.bijective) (x : CId)
    : r.call (r.callInv x) = x := by
  obtain ⟨y, rfl⟩ := h.2.2.2.2.2.2.2.1 x
  rw [h.2.2.2.2.2.2.2.2 y]

theorem PlaceRel.rename_eq {A : LVar → LVar → Prop} {f : LVar → LVar} {p q : Place}
    (h : PlaceRel A p q) (hf : ∀ x y, A x y → f x = y)
    : q = p.rename f := by
  induction p generalizing q with
  | pV x => cases q <;> simp only [PlaceRel] at h; simp [hf _ _ h]
  | pN p n ih | pI p n ih =>
      cases q <;> simp only [PlaceRel] at h
      simp [ih h.1, h.2]

theorem ValRel.rename_eq {A : LVar → LVar → Prop} {B : BId → BId → Prop} {r : Renaming}
    {v w : Val} (h : ValRel A B v w) (hA : ∀ x y, A x y → r.var x = y)
    (hB : ∀ b, v.containsBId b → ∀ c, B b c → r.borrow b = c)
    : w = v.rename r := by
  induction v using Val.induction generalizing w with
  | tuple vs ih | arr vs ih =>
      cases w <;> simp only [ValRel, valsRel_iff] at h
      simp only [Val.rename]
      congr 1
      simp at hB
      induction h with
      | nil => rfl
      | cons h _ ih' =>
          simp at ih hB
          rw [List.map_cons, ← ih.1 h (by grind), ← ih' ih.2 (by grind)]
  | b | z => cases w <;> simp_all
  | refS | refM =>
      cases w <;> simp only [ValRel] at h
      simp only [Val.rename, h.1.rename_eq hA, hB _ (by simp) _ h.2]

/-- Values and states contain finitely many borrow identifiers. -/
theorem Val.finite_bids (v : Val) : ∃ L : List BId, ∀ b, v.containsBId b → b ∈ L := by
  induction v using Val.induction with
  | tuple vs ih | arr vs ih =>
      suffices ∃ L : List BId, ∀ v ∈ vs, ∀ b, v.containsBId b → b ∈ L by
        obtain ⟨L, hL⟩ := this
        exact ⟨L, fun b hb => by simp at hb; obtain ⟨v, hv, hb⟩ := hb; exact hL v hv b hb⟩
      induction vs with
      | nil => exact ⟨[], by simp⟩
      | cons v vs ih' =>
          simp at ih
          obtain ⟨L1, h1⟩ := ih.1
          obtain ⟨L2, h2⟩ := ih' ih.2
          exact ⟨L1 ++ L2, by simp; grind⟩
  | b | z => exact ⟨[], by simp⟩
  | refS p b | refM p b => exact ⟨[b], by simp⟩

theorem SymState.finite_bids (σ : SymState)
    : ∃ L : List BId, ∀ b, σ.containsBId b → b ∈ L := by
  simp only [SymState.containsBId]
  generalize σ.range = l
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons s l ih =>
      obtain ⟨L, h⟩ := ih
      cases s with
      | sym => exact ⟨L, by simpa using h⟩
      | val v =>
          obtain ⟨L', h'⟩ := v.finite_bids
          exact ⟨L' ++ L, by simp at h ⊢; grind⟩

/-- A renaming that agrees with `A`, `B` and a given renaming of call identifiers. -/
theorem exists_renaming {A : LVar → LVar → Prop} {B : BId → BId → Prop} (hA : Inj A)
    (hB : Inj B) {L : List LVar} (hL : ∀ x y, A x y → x ∈ L) (L' : List BId)
    {r₀ : Renaming} (h₀ : r₀.bijective)
    : ∃ r : Renaming,
        r.bijective
        ∧ r.call = r₀.call
        ∧ (∀ x y, A x y → r.var x = y)
        ∧ ∀ b ∈ L', ∀ c, B b c → r.borrow b = c := by
  obtain ⟨f, g, h1, h2, h3⟩ := exists_perm hA L
  obtain ⟨f', g', h4, h5, h6⟩ := exists_perm hB L'
  exact ⟨⟨f, g, f', g', r₀.call, r₀.callInv⟩,
    Renaming.bijective_of_inv h1 h2 h4 h5 h₀.2.2.2.2.2.2.2.2 (Renaming.call_inv h₀), rfl,
    fun x y h => h3 x (hL x y h) y h, h6⟩

theorem StRel.eqModR {A : LVar → LVar → Prop} {B : BId → BId → Prop} (hA : Inj A)
    (hB : Inj B) {xs : List LVar} (hx : ∀ x ∈ xs, A x x) {L₀ : List LVar}
    (hL₀ : ∀ x y, A x y → x ∈ L₀) {σ σ' : SymState}
    (h : StRel A B σ σ')
    : σ.eqModR σ' xs := by
  obtain ⟨L, hL⟩ := σ.finite_bids
  obtain ⟨r, hr, _, hv, hb⟩ := exists_renaming hA hB hL₀ L (r₀ := .id) (by simp)
  have key : ∀ u v, A u v → σ'.find? v = renameOptVal (σ.find? u) r := by
    intro u v huv
    rcases h.find u v huv with ⟨h1, h2⟩ | ⟨s, s', h1, h2, h3⟩
    · rw [h1, h2]; rfl
    rw [h1, h2]
    cases s <;> cases s' <;> simp only [SValRel] at h3
    · rfl
    · simp only [renameOptVal, SVal.rename]
      rw [h3.rename_eq hv fun b hb' => hb b (hL b (SymState.containsBId_of_find h1 hb'))]
  refine ⟨r, hr, fun x hxs => hv _ _ (hx x hxs), fun u hu => ?_, fun v hv' => ?_⟩
  · obtain ⟨v, huv⟩ := h.left u hu
    rw [hv u v huv, key u v huv]
    refine ⟨(h.mem_iff huv).mp hu, ?_⟩
    rcases σ.find? u with _ | _ | w
    · rfl
    · rfl
    · simp only [renameOptVal, SVal.rename, Val.rename_inv w r hr]
  · obtain ⟨u, huv⟩ := h.right v hv'
    have : r.varInv v = u := by rw [← hv u v huv]; exact hr.2.2.2.2.1 u
    rw [this]
    exact ⟨(h.mem_iff huv).mpr hv', key u v huv⟩

/-! ### Events and trace elements -/

/-- Two events are equal up to names. -/
inductive EvRel (A : LVar → LVar → Prop) (B : BId → BId → Prop) (C : CId → CId → Prop)
    : EventMarker → EventMarker → Prop where
  | panic : EvRel A B C .panicEv .panicEv
  | inv (hi : C i i') (hv : List.Forall₂ (ValRel A B) vs vs')
    : EvRel A B C (.invEv foo i vs) (.invEv foo i' vs')
  | invR (hi : C i i') (hv : List.Forall₂ (ValRel A B) vs vs')
    : EvRel A B C (.invREv foo i (vs.map .val)) (.invREv foo i' (vs'.map .val))
  | ret (hv : ValRel A B v v') : EvRel A B C (.retEv v) (.retEv v')
  | compR (hi : C i i') (hv : ValRel A B v v')
    : EvRel A B C (.compREv i (.val v)) (.compREv i' (.val v'))

theorem valsRel_rename_eq {A : LVar → LVar → Prop} {B : BId → BId → Prop} {r : Renaming}
    {vs ws : List Val} (h : List.Forall₂ (ValRel A B) vs ws)
    (hA : ∀ x y, A x y → r.var x = y)
    (hB : ∀ b, (Val.tuple vs).containsBId b → ∀ c, B b c → r.borrow b = c)
    : ws = vs.map (·.rename r) := by
  have : ValRel A B (.tuple vs) (.tuple ws) := by simpa [valsRel_iff] using h
  simpa using this.rename_eq hA hB

set_option linter.unusedTactic false in
theorem EvRel.eqModR {A : LVar → LVar → Prop} {B : BId → BId → Prop}
    {C : CId → CId → Prop} (hA : Inj A) (hB : Inj B) {xs L : List LVar}
    (hx : ∀ x ∈ xs, A x x) (hL : ∀ x y, A x y → x ∈ L) {ev ev' : EventMarker}
    (h : EvRel A B C ev ev') {r₀ : Renaming} (h₀ : r₀.bijective)
    (hC : ∀ i j, C i j → r₀.call i = j)
    : ev.eqModR ev' xs r₀.call := by
  have ex := exists_renaming hA hB hL (r₀ := r₀) (h₀ := h₀)
  cases h with
  | panic =>
      obtain ⟨r, h1, h2, h3, h4⟩ := ex []
      exact ⟨r, h1, h2, fun x hxs => h3 _ _ (hx x hxs), rfl⟩
  | @inv _ _ vs vs' _ hi hv | @invR _ _ vs vs' _ hi hv =>
      obtain ⟨L', hL'⟩ := (Val.tuple vs).finite_bids
      obtain ⟨r, h1, h2, h3, h4⟩ := ex L'
      refine ⟨r, h1, h2, fun x hxs => h3 _ _ (hx x hxs), ?_⟩
      have := valsRel_rename_eq hv h3 fun b hb => h4 b (hL' b hb)
      simp only [EventMarker.rename, h2, hC _ _ hi, this, List.map_map]
      try rfl
  | @ret v _ hv =>
      obtain ⟨L', hL'⟩ := v.finite_bids
      obtain ⟨r, h1, h2, h3, h4⟩ := ex L'
      refine ⟨r, h1, h2, fun x hxs => h3 _ _ (hx x hxs), ?_⟩
      rw [EventMarker.rename, hv.rename_eq h3 fun b hb => h4 b (hL' b hb)]
  | @compR _ _ v _ hi hv =>
      obtain ⟨L', hL'⟩ := v.finite_bids
      obtain ⟨r, h1, h2, h3, h4⟩ := ex L'
      refine ⟨r, h1, h2, fun x hxs => h3 _ _ (hx x hxs), ?_⟩
      rw [EventMarker.rename, hv.rename_eq h3 fun b hb => h4 b (hL' b hb), h2, hC _ _ hi]
      rfl

/--
  Two trace elements are equal modulo every renaming that agrees with `C` on the call identifiers. The
  renaming is chosen at the end, because it has to be the same for the whole trace.
-/
def ElemRel (xs : List LVar) (C : CId → CId → Prop) (te te' : _root_.TraceElem) : Prop :=
  te.isState = te'.isState
  ∧ ∀ r : Renaming,
      r.bijective → (∀ i j, C i j → r.call i = j) → TraceElem.eqModR r.call xs te te'

theorem ElemRel.mono {xs : List LVar} {C C' : CId → CId → Prop}
    (hC : ∀ i j, C i j → C' i j) {te te' : _root_.TraceElem} (h : ElemRel xs C te te')
    : ElemRel xs C' te te' :=
  ⟨h.1, fun r hr hC' => h.2 r hr fun i j hij => hC' i j (hC i j hij)⟩

theorem ElemRel.symm {xs : List LVar} {C : CId → CId → Prop} {te te' : _root_.TraceElem}
    (h : ElemRel xs C te te')
    : ElemRel xs (flip C) te' te := by
  refine ⟨h.1.symm, fun r hr hC => ?_⟩
  have := h.2 r.inv (r.inv_bij hr) fun i j hij => by
    show r.callInv i = j
    rw [← hC j i hij]; exact hr.2.2.2.2.2.2.2.2 j
  cases te <;> cases te' <;> simp only [TraceElem.eqModR] at this ⊢
  · exact SymState.eqModR.symm _ _ _ this
  · exact ⟨this.1.symm (r.inv_bij hr), SymState.eqModR.symm _ _ _ this.2.1,
      SymState.eqModR.symm _ _ _ this.2.2⟩

/-! ### Similar configurations -/

/-- The last events of two similar traces. Their names only matter for a pending call or return. -/
inductive LastRel (A : LVar → LVar → Prop) (B : BId → BId → Prop) (C : CId → CId → Prop)
    : Option EventMarker → Option EventMarker → Prop where
  | none : LastRel A B C none none
  | panic : LastRel A B C (some .panicEv) (some .panicEv)
  | inv (hi : C i i') (hv : List.Forall₂ (ValRel A B) vs vs')
    : LastRel A B C (some (.invEv foo i vs)) (some (.invEv foo i' vs'))
  | ret (hv : ValRel A B v v') : LastRel A B C (some (.retEv v)) (some (.retEv v'))
  | invR : LastRel A B C (some (.invREv foo i eps)) (some (.invREv foo' i' eps'))
  | compR : LastRel A B C (some (.compREv i ep)) (some (.compREv i' ep'))

/--
  The configurations `sh, k` and `sh', k'` with the last states `σ` and `σ'` are equal up to names. `xs`
  are the variables that have the same name on both sides. `A` relates only variables that have been in
  the traces, so a fresh variable is not related yet.
-/
structure Sim (xs : List LVar) (A : LVar → LVar → Prop) (B : BId → BId → Prop)
    (C : CId → CId → Prop) (σ σ' : SymState) (sh sh' : SymTrace) (k k' : List ContMarker)
    : Prop where
  injA : Inj A
  injB : Inj B
  injC : Inj C
  same : ∀ x ∈ xs, A x x
  vars : ∀ u v, A u v → sh.containsVar u ∧ sh'.containsVar v
  lastState : sh.last? = some σ
  lastState' : sh'.last? = some σ'
  state : StRel A B σ σ'
  stack : List.Forall₂ (fun m m' => ERel A B C m.expr m'.expr) k k'
  wf : _root_.wf sh
  wf' : _root_.wf sh'
  trace : List.Forall₂ (ElemRel xs C) sh sh'
  ids : ∀ i j, C i j → ∃ f vs, .invEv f i vs ∈ sh.events
  ids' : ∀ i j, C i j → ∃ f vs, .invEv f j vs ∈ sh'.events
  lastEv : LastRel A B C sh.events.getLast? sh'.events.getLast?
  panic : .panicEv ∈ sh.events ↔ .panicEv ∈ sh'.events

theorem forall₂_concat {R : α → β → Prop} {l : List α} {a : α} {l'}
    (h : List.Forall₂ R (l ++ [a]) l')
    : ∃ m b, l' = m ++ [b] ∧ List.Forall₂ R l m ∧ R a b := by
  induction l generalizing l' with
  | nil =>
      cases h with
      | cons h h' => cases h'; exact ⟨[], _, rfl, .nil, h⟩
  | cons c l ih =>
      cases h with
      | cons h h' =>
          obtain ⟨m, b, rfl, h1, h2⟩ := ih h'
          exact ⟨_ :: m, b, rfl, .cons h h1, h2⟩

theorem forall₂_append {R : α → β → Prop} {l m : List α} {l' m' : List β}
    (h : List.Forall₂ R l l') (h' : List.Forall₂ R m m')
    : List.Forall₂ R (l ++ m) (l' ++ m') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

section
variable {xs : List LVar} {A A' : LVar → LVar → Prop} {B B' : BId → BId → Prop}
  {C C' : CId → CId → Prop} {σ σ' τ τ' : SymState} {sh sh' : SymTrace}
  {k k' : List ContMarker}

theorem LastRel.symm {o o' : Option EventMarker} (h : LastRel A B C o o')
    : LastRel (flip A) (flip B) (flip C) o' o := by
  cases h with
  | none => exact .none
  | panic => exact .panic
  | inv h1 h2 => exact .inv h1 ((forall₂_flip h2).imp fun _ _ h => h.symm)
  | ret h1 => exact .ret h1.symm
  | invR => exact .invR
  | compR => exact .compR

theorem LastRel.mono {o o' : Option EventMarker} (h : LastRel A B C o o')
    (hA : ∀ u v, A u v → A' u v)
    : LastRel A' B C o o' := by
  cases h with
  | none => exact .none
  | panic => exact .panic
  | inv h1 h2 => exact .inv h1 (h2.imp fun _ _ h => h.mono hA fun _ _ h _ _ => h)
  | ret h1 => exact .ret (h1.mono hA fun _ _ h _ _ => h)
  | invR => exact .invR
  | compR => exact .compR

theorem Sim.symm (h : Sim xs A B C σ σ' sh sh' k k')
    : Sim xs (flip A) (flip B) (flip C) σ' σ sh' sh k' k where
  injA := h.injA.flip
  injB := h.injB.flip
  injC := h.injC.flip
  same := h.same
  vars u v huv := (h.vars v u huv).symm
  lastState := h.lastState'
  lastState' := h.lastState
  state := h.state.symm
  stack :=
    (forall₂_flip h.stack).imp
      fun _ _ h =>
        (Alpha.symm h).mono (fun _ _ h => h) (fun _ _ h => h) fun _ _ h _ _ => h.symm
  wf := h.wf'
  wf' := h.wf
  trace := (forall₂_flip h.trace).imp fun _ _ h => h.symm
  ids i j hij := h.ids' j i hij
  ids' i j hij := h.ids j i hij
  lastEv := h.lastEv.symm
  panic := h.panic.symm

theorem Sim.base (h : Sim xs A B C σ σ' sh sh' k k')
    : List.Forall₂ (ElemRel xs C) sh.base sh'.base := by
  rcases List.eq_nil_or_concat sh with hs | ⟨l, a, hs⟩
  · exact absurd hs (last?_ne_nil h.lastState)
  · have ht := h.trace
    rw [hs, List.concat_eq_append] at ht
    obtain ⟨m, b, hm, h1, h2⟩ := forall₂_concat ht
    rw [hs, hm, List.concat_eq_append]
    have hk := h2.1
    cases a <;> cases b <;> simp [TraceElem.isState] at hk
    · simpa [SymTrace.base] using h1
    · simpa [SymTrace.base] using forall₂_append h1 (.cons h2 .nil)

theorem ERel.mono {e e' : RExp} (h : ERel A B C e e') (hA : ∀ u v, A u v → A' u v)
    (hC : ∀ i j, C i j → C' i j)
    (hB : ∀ b c, B b c → e.containsBId b → e'.containsBId c → B' b c)
    : ERel A' B' C' e e' :=
  Alpha.mono h hA hC
    fun _ _ hv h1 h2 =>
      hv.mono hA fun b c hbc hb hc => hB b c hbc (h1 b hb) (h2 c hc)

theorem forall₂_stack_mono (h : List.Forall₂ (fun m m' => ERel A B C m.expr m'.expr) k k')
    (hA : ∀ u v, A u v → A' u v) (hC : ∀ i j, C i j → C' i j)
    (hB
      : ∀ b c,
          B b c → k.any (·.expr.containsBId b) → k'.any (·.expr.containsBId c) → B' b c)
    : List.Forall₂ (fun m m' => ERel A' B' C' m.expr m'.expr) k k' := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
      simp only [List.any_cons, Bool.or_eq_true] at hB
      exact .cons (h.mono hA hC fun b c h1 h2 h3 => hB b c h1 (.inl h2) (.inl h3))
        (ih fun b c h1 h2 h3 => hB b c h1 (.inr h2) (.inr h3))

/-- Both traces are extended by a state. -/
theorem Sim.addState (h : Sim xs A B C σ σ' sh sh' k k') {m m' : List ContMarker}
    (hA : Inj A') (hAA : ∀ u v, A u v → A' u v) (hτ : StRel A' B τ τ')
    (hd : ∀ u v, A' u v → A u v ∨ u ∈ τ.dom ∧ v ∈ τ'.dom)
    (hm : List.Forall₂ (fun m m' => ERel A' B C m.expr m'.expr) m m')
    (hw : _root_.wf (sh ++ [.state τ])) (hw' : _root_.wf (sh' ++ [.state τ']))
    : Sim xs A' B C τ τ' (sh ++ [.state τ]) (sh' ++ [.state τ']) m m' := by
  have he : ∀ (sh : SymTrace) (τ : SymState), SymTrace.events (sh ++ [.state τ]) = sh.events := by
    simp
  have hx : ∀ x ∈ xs, A' x x := fun x hx => hAA x x (h.same x hx)
  have hn : ∀ u v, A' u v → SymTrace.containsVar (sh ++ [.state τ]) u
      ∧ SymTrace.containsVar (sh' ++ [.state τ']) v := by
    intro u v huv
    rw [SymTrace.containsVar_state, SymTrace.containsVar_state]
    exact (hd u v huv).elim (fun h1 => (h.vars u v h1).imp .inl .inl) (.imp .inr .inr)
  obtain ⟨L, hL⟩ := SymTrace.containsVar_finite (sh ++ [.state τ])
  refine ⟨
    hA,
    h.injB,
    h.injC,
    hx,
    hn,
    by simp,
    by simp,
    hτ,
    hm,
    hw,
    hw',
    ?_,
    ?_,
    ?_,
    ?_,
    ?_
  ⟩
  · exact forall₂_append h.trace (.cons ⟨rfl, fun _ _ _ =>
      hτ.eqModR hA h.injB hx fun u v huv => hL u (hn u v huv).1⟩ .nil)
  · rw [he]; exact h.ids
  · rw [he]; exact h.ids'
  · rw [he, he]; exact h.lastEv.mono hAA
  · rw [he, he]; exact h.panic

/-- Both traces are extended by an event. -/
theorem Sim.addEvent (h : Sim xs A B C σ σ' sh sh' k k') {m m' : List ContMarker}
    {ev ev' : EventMarker} (hA : Inj A') (hAA : ∀ u v, A u v → A' u v) (hC : Inj C')
    (hCC : ∀ i j, C i j → C' i j)
    (hids
      : ∀ i j,
          C' i j → C i j ∨ (∃ f vs, ev = .invEv f i vs) ∧ ∃ f vs, ev' = .invEv f j vs)
    (hτ : StRel A' B τ τ')
    (hd : ∀ u v, A' u v → A u v ∨ u ∈ τ.dom ∧ v ∈ τ'.dom) (hev : EvRel A' B C' ev ev')
    (hm : List.Forall₂ (fun m m' => ERel A' B C' m.expr m'.expr) m m')
    (hw : _root_.wf (sh.base ++ [.event σ ev τ]))
    (hw' : _root_.wf (sh'.base ++ [.event σ' ev' τ']))
    : Sim xs A' B C' τ τ' (sh.base ++ [.event σ ev τ]) (sh'.base ++ [.event σ' ev' τ']) m
        m' := by
  have he : ∀ (sh : SymTrace) (σ : SymState) (ev : EventMarker) (τ : SymState),
      SymTrace.events (sh.base ++ [.event σ ev τ]) = sh.events ++ [ev] := by
    intro sh σ ev τ
    rw [← SymTrace.events_base sh]; simp
  have hx : ∀ x ∈ xs, A' x x := fun x hx => hAA x x (h.same x hx)
  have hn : ∀ u v, A' u v → SymTrace.containsVar (sh.base ++ [.event σ ev τ]) u
      ∧ SymTrace.containsVar (sh'.base ++ [.event σ' ev' τ']) v := by
    intro u v huv
    rw [SymTrace.containsVar_event h.lastState, SymTrace.containsVar_event h.lastState']
    exact (hd u v huv).elim (fun h1 => (h.vars u v h1).imp .inl .inl) (.imp .inr .inr)
  obtain ⟨L, hL⟩ := SymTrace.containsVar_finite (sh.base ++ [.event σ ev τ])
  have hL : ∀ u v, A' u v → u ∈ L := fun u v huv => hL u (hn u v huv).1
  refine ⟨hA, h.injB, hC, hx, hn, by simp, by simp, hτ, hm, hw, hw', ?_, ?_, ?_, ?_, ?_⟩
  · refine forall₂_append (h.base.imp fun _ _ h => h.mono hCC) (.cons ⟨rfl, fun r hr hr' => ?_⟩ .nil)
    exact ⟨hev.eqModR hA h.injB hx hL hr hr',
      h.state.eqModR h.injA h.injB h.same fun u v huv => hL u v (hAA u v huv),
      hτ.eqModR hA h.injB hx hL⟩
  · intro i j hij
    rw [he]
    rcases hids i j hij with h1 | ⟨⟨f, vs, rfl⟩, _⟩
    · obtain ⟨f, vs, h2⟩ := h.ids i j h1; exact ⟨f, vs, List.mem_append_left _ h2⟩
    · exact ⟨f, vs, by simp⟩
  · intro i j hij
    rw [he]
    rcases hids i j hij with h1 | ⟨_, ⟨f, vs, rfl⟩⟩
    · obtain ⟨f, vs, h2⟩ := h.ids' i j h1; exact ⟨f, vs, List.mem_append_left _ h2⟩
    · exact ⟨f, vs, by simp⟩
  · rw [he, he, List.getLast?_concat, List.getLast?_concat]
    cases hev with
    | panic => exact .panic
    | inv hi hv => exact .inv hi hv
    | invR => exact .invR
    | ret hv => exact .ret hv
    | compR => exact .compR
  · rw [he, he, List.mem_append, List.mem_append, h.panic]
    cases hev <;> simp

/-! ### Rules (50) and (52) -/

/-- Rules (50) and (52) apply after different events: `sh` is running, or its last event is a return. -/
def EvalMode (sh : SymTrace) : Prop := sh.running ∨ ∃ v, sh.returned? = some v

theorem Sim.running_eq (h : Sim xs A B C σ σ' sh sh' k k')
    : sh.running = sh'.running := by
  have := h.lastEv
  unfold SymTrace.running
  revert this
  generalize sh.events.getLast? = o, sh'.events.getLast? = o'
  intro h; cases h <;> rfl

theorem Sim.returned (h : Sim xs A B C σ σ' sh sh' k k') {v : Val}
    (hr : sh.returned? = some v)
    : ∃ v', sh'.returned? = some v' ∧ ValRel A B v v' := by
  have := h.lastEv
  unfold SymTrace.returned? at hr ⊢
  revert this hr
  generalize sh.events.getLast? = o, sh'.events.getLast? = o'
  intro hr h
  cases h <;> simp at hr
  subst hr
  exact ⟨_, rfl, ‹_›⟩

/-- The borrow identifiers that do not occur in the configurations may be related differently. -/
theorem Sim.lastEv_mono (h : Sim xs A B C σ σ' sh sh' k k') (hm : EvalMode sh)
    (hB
      : ∀ b c,
          B b c → Config.containsBId ⟨sh, k⟩ b → Config.containsBId ⟨sh', k'⟩ c → B' b c)
    : LastRel A B' C sh.events.getLast? sh'.events.getLast? := by
  have hl := h.lastEv
  unfold EvalMode SymTrace.running SymTrace.returned? at hm
  unfold Config.containsBId SymTrace.returned? at hB
  revert hl hm hB
  generalize sh.events.getLast? = o, sh'.events.getLast? = o'
  intro hm hB hl
  cases hl with
  | none => exact .none
  | panic => simp at hm
  | inv => simp at hm
  | ret hv =>
      exact .ret
        (hv.mono (fun _ _ h => h)
          fun b c h1 h2 h3 => hB b c h1 (by simp [h2]) (by simp [h3]))
  | invR => exact .invR
  | compR => exact .compR

theorem ConcrMap.empty_applyOnState (hc : σ.isConcrete)
    : ConcrMap.empty.applyOnState σ = σ :=
  ConcrMap.applyOnState_of_isConcrete _ _ hc

/-- Every result of `eval` can be appended on the other side as well, if it uses a fresh `i₀`. -/
theorem Sim.eval_exists (h : Sim xs A B C σ σ' sh sh' k k') {used used' : Used}
    {τ τ' : SymTrace} {m m' : ContMarker}
    (hr : ResRel A B C σ σ' used used' (τ, m) (τ', m')) {ρ : ConcrMap} (hρ : ρ.isForTr τ)
    {s : SymTrace} (hs : chop sh (ρ.applyOnTrace τ) = some s) (hw : _root_.wf s)
    {i₀ : CId} (hi : InvId i₀ (τ', m')) (hi₀ : ¬ ∃ f vs, .invEv f i₀ vs ∈ sh'.events)
    : ∃ (s' : SymTrace) (ρ' : ConcrMap),
        ρ'.isForTr τ' ∧ chop sh' (ρ'.applyOnTrace τ') = some s' ∧ _root_.wf s' := by
  have hc := last_isConcrete h.wf h.lastState
  have hc' := last_isConcrete h.wf' h.lastState'
  have hf := ρ.applyOnState_of_isConcrete σ hc
  have hf' := ConcrMap.empty_applyOnState hc'
  have ho : (TraceElem.event σ' .panicEv σ').ok :=
    ⟨hc', hc', rfl, SymState.extends_refl σ'⟩
  -- the event of `s` shows that there is no panic yet
  have np : ∀ {ev τ₀}, chop sh [.event σ ev τ₀] = some s → .panicEv ∉ SymTrace.events sh'.base := by
    intro ev τ₀ hs
    rw [(chop_event_iff h.lastState).mp hs] at hw
    have := (wf_event_iff.mp hw).2.2.2
    rwa [SymTrace.events_base, ← h.panic, ← SymTrace.events_base]
  cases hr with
  | silent | borrow =>
      refine ⟨sh', .empty, ?_, ?_, h.wf'⟩
      · simpa [-ConcrMap.isFor] using ConcrMap.empty_isFor hc'
      · simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
          ConcrMap.applyOnTraceElem, hf']
        exact (chop_singleton_iff h.lastState').mpr rfl
  | @update _ τ₁ τ₁' _ _ _ _ _ _ h1 h2 _ =>
      refine ⟨sh' ++ [.state τ₁'], .empty, ?_, ?_, ?_⟩
      · simpa [-ConcrMap.isFor]
          using And.intro (ConcrMap.empty_isFor hc') (ConcrMap.empty_isFor (h2 hc'))
      · simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
          ConcrMap.applyOnTraceElem, hf', ConcrMap.empty_applyOnState (h2 hc')]
        exact (chop_states_iff h.lastState').mpr rfl
      · exact wf_state_iff.mpr ⟨h.wf', h2 hc'⟩
  | panic =>
      simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf]
        at hs
      refine ⟨sh'.base ++ [.event σ' .panicEv σ'], .empty, ?_, ?_, ?_⟩
      · simpa [-ConcrMap.isFor] using ConcrMap.empty_isFor hc'
      · simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
          ConcrMap.applyOnTraceElem, hf']
        exact (chop_event_iff h.lastState').mpr rfl
      · exact wf_event_iff.mpr ⟨wf_base h.wf', ho, rfl, np hs⟩
  | @ret v v' _ _ _ _ =>
      simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf]
        at hs
      refine ⟨sh'.base ++ [.event σ' (.retEv v') σ'], .empty, ?_, ?_, ?_⟩
      · simpa [-ConcrMap.isFor] using ConcrMap.empty_isFor hc'
      · simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
          ConcrMap.applyOnTraceElem, hf']
        exact (chop_event_iff h.lastState').mpr rfl
      · exact wf_event_iff.mpr ⟨wf_base h.wf', ho, rfl, np hs⟩
  | @inv vs vs' i i' _ _ foo _ _ =>
      simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf]
        at hs
      obtain rfl : i' = i₀ := hi σ' foo i' vs' σ' (by simp)
      refine ⟨sh'.base ++ [.event σ' (.invEv foo i' vs') σ'], .empty, ?_, ?_, ?_⟩
      · simpa [-ConcrMap.isFor] using ConcrMap.empty_isFor hc'
      · simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
          ConcrMap.applyOnTraceElem, hf']
        exact (chop_event_iff h.lastState').mpr rfl
      · refine wf_event_iff.mpr ⟨wf_base h.wf', ho, ?_, np hs⟩
        rw [wfEv_inv_iff, SymTrace.events_base]; exact hi₀
  | @comp i i' X X' _ _ hC hX hX' _ =>
      obtain ⟨v, hv, rfl⟩ := compR_elim h.lastState hc hX.1 hρ hs hw
      obtain ⟨v', hv', _⟩ := h.returned hv
      have := (wf_event_iff.mp hw).2.2.2
      rw [SymTrace.events_base, h.panic] at this
      exact compR_intro i' h.lastState' hX'.1 h.wf' hv' this

/-- Related results of `eval` lead to similar configurations. -/
theorem Sim.eval_step (h : Sim xs A B C σ σ' sh sh' k k') (hmode : EvalMode sh)
    {τ τ' : SymTrace} {m m' : ContMarker}
    (hr : ResRel A B C σ σ' (Config.used ⟨sh, k⟩) (Config.used ⟨sh', k'⟩) (τ, m) (τ', m'))
    {ρ ρ' : ConcrMap} (hρ : ρ.isForTr τ) (hρ' : ρ'.isForTr τ') {s s' : SymTrace}
    (hs : chop sh (ρ.applyOnTrace τ) = some s)
    (hs' : chop sh' (ρ'.applyOnTrace τ') = some s') (hw : _root_.wf s)
    (hw' : _root_.wf s') {l l' : List ContMarker} (hk : l ⊆ k) (hk' : l' ⊆ k')
    (hl : List.Forall₂ (fun m m' => ERel A B C m.expr m'.expr) l l')
    : ∃ A' B' C' τ τ', Sim xs A' B' C' τ τ' s s' (m :: l) (m' :: l') := by
  have hc := last_isConcrete h.wf h.lastState
  have hc' := last_isConcrete h.wf' h.lastState'
  have hf := ρ.applyOnState_of_isConcrete σ hc
  have hf' := ρ'.applyOnState_of_isConcrete σ' hc'
  have rfl' : ∀ (l l' : List ContMarker) b c, B b c → l.any (·.expr.containsBId b)
      → l'.any (·.expr.containsBId c) → B b c := fun _ _ _ _ h _ _ => h
  cases hr with
  | silent hm =>
      simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf, hf', chop_singleton_iff h.lastState,
        chop_singleton_iff h.lastState']
        at hs hs'
      subst hs hs'
      exact ⟨A, B, C, σ, σ', { h with stack := .cons hm hl }⟩
  | @borrow b b' _ _ hb hb' hm =>
      have hb₂ : Config.containsBId ⟨sh, k⟩ b = false := hb.2
      have hb₂' : Config.containsBId ⟨sh', k'⟩ b' = false := hb'.2
      simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf, hf', chop_singleton_iff h.lastState,
        chop_singleton_iff h.lastState']
        at hs hs'
      subst hs hs'
      have hB : ∀ (P Q : BId → Prop), ¬ P b → ¬ Q b' → ∀ c d, B c d → P c → Q d → upd B b b' c d :=
        fun P Q h1 h2 c d h h3 h4 =>
          .inr ⟨by rintro rfl; exact h1 h3, by rintro rfl; exact h2 h4, h⟩
      have hany : ∀ {l k : List ContMarker} {sh : SymTrace} {b}, l ⊆ k
          → Config.containsBId ⟨sh, k⟩ b = false → ¬ l.any (·.expr.containsBId b) := by
        intro l k sh b hlk hb hl
        simp only [Config.containsBId, Bool.or_eq_false_iff, List.any_eq_false] at hb
        obtain ⟨m, hm, hbm⟩ := List.any_eq_true.mp hl
        exact hb.1 m (hlk hm) hbm
      exact ⟨
        A,
        upd B b b',
        C,
        σ,
        σ',
        {
          h with
            injB := h.injB.upd b b'
            state :=
              h.state.mono
                (hB
                  (σ.containsBId · = true)
                  (σ'.containsBId · = true)
                  (by simp only [hb.1]; simp)
                  (by simp only [hb'.1]; simp))
            stack :=
              .cons hm
                (forall₂_stack_mono hl (fun _ _ h => h) (fun _ _ h => h)
                  (hB (fun b => l.any (·.expr.containsBId b) = true)
                    (fun b => l'.any (·.expr.containsBId b) = true) (hany hk hb.2)
                    (hany hk' hb'.2)))
            lastEv :=
              h.lastEv_mono hmode
                (hB (Config.containsBId ⟨_, k⟩ · = true)
                  (Config.containsBId ⟨_, k'⟩ · = true) (by simp [hb₂])
                  (by simp [hb₂']))
        }
      ⟩
  | @update A' τ₁ τ₁' _ _ hA hAA hτ hd h1 h2 hm =>
      simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf, hf', ρ.applyOnState_of_isConcrete _ (h1 hc),
        ρ'.applyOnState_of_isConcrete _ (h2 hc'), chop_states_iff h.lastState,
        chop_states_iff h.lastState']
        at hs hs'
      subst hs hs'
      exact ⟨A', B, C, τ₁, τ₁', h.addState hA hAA hτ hd
        (.cons hm (forall₂_stack_mono hl hAA (fun _ _ h => h) (rfl' _ _))) hw hw'⟩
  | panic hm =>
      simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf, hf', ConcrMap.applyOnEvent,
        chop_event_iff h.lastState, chop_event_iff h.lastState']
        at hs hs'
      subst hs hs'
      exact ⟨A, B, C, σ, σ', h.addEvent h.injA (fun _ _ h => h) h.injC (fun _ _ h => h)
        (fun _ _ h => .inl h) h.state (fun _ _ h => .inl h) .panic (.cons hm hl) hw hw'⟩
  | ret hv hm =>
      simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf, hf', ConcrMap.applyOnEvent,
        chop_event_iff h.lastState, chop_event_iff h.lastState']
        at hs hs'
      subst hs hs'
      exact ⟨
        A,
        B,
        C,
        σ,
        σ',
        h.addEvent h.injA (fun _ _ h => h) h.injC (fun _ _ h => h) (fun _ _ h => .inl h)
          h.state (fun _ _ h => .inl h) (.ret hv) (.cons hm hl) hw hw'
      ⟩
  | @inv vs vs' i i' _ _ foo hv hm =>
      simp only [ConcrMap.applyOnTrace, List.map_cons, List.map_nil,
        ConcrMap.applyOnTraceElem, hf, hf', ConcrMap.applyOnEvent,
        chop_event_iff h.lastState, chop_event_iff h.lastState']
        at hs hs'
      subst hs hs'
      have h1 := wfEv_inv_iff.mp (wf_event_iff.mp hw).2.2.1
      have h2 := wfEv_inv_iff.mp (wf_event_iff.mp hw').2.2.1
      rw [SymTrace.events_base] at h1 h2
      have hCC := upd_of_fresh (R := C) (x := i) (y := i')
        (fun j hj => h1 (h.ids _ _ hj)) (fun j hj => h2 (h.ids' _ _ hj))
      refine ⟨
        A,
        B,
        upd C i i',
        σ,
        σ',
        h.addEvent h.injA (fun _ _ h => h) (h.injC.upd i i') hCC
          ?_ h.state (fun _ _ h => .inl h) (.inv (.inl ⟨rfl, rfl⟩) hv)
          (.cons (hm _ hCC (.inl ⟨rfl, rfl⟩))
            (forall₂_stack_mono hl (fun _ _ h => h) hCC (rfl' _ _))) hw hw'
      ⟩
      rintro a b (⟨rfl, rfl⟩ | ⟨_, _, h⟩)
      · exact .inr ⟨⟨foo, vs, rfl⟩, ⟨foo, vs', rfl⟩⟩
      · exact .inl h
  | @comp i i' X X' _ _ hC hX hX' hm =>
      obtain ⟨v, hv, rfl⟩ := compR_elim h.lastState hc hX.1 hρ hs hw
      obtain ⟨w, hw₀, rfl⟩ := compR_elim h.lastState' hc' hX'.1 hρ' hs' hw'
      obtain ⟨v', hv', hvv⟩ := h.returned hv
      obtain rfl : v' = w := Option.some.inj (hv'.symm.trans hw₀)
      have hXl : ∀ v, ¬ A X v := fun v hv => by
        have := (h.vars _ _ hv).1; simp [show sh.containsVar X = false from hX.2] at this
      have hXr : ∀ u, ¬ A u X' := fun u hu => by
        have := (h.vars _ _ hu).2; simp [show sh'.containsVar X' = false from hX'.2] at this
      have hAA := upd_of_fresh (R := A) hXl hXr
      exact ⟨upd A X X', B, C, _, _, h.addEvent (h.injA.upd X X') hAA h.injC (fun _ _ h => h)
        (fun _ _ h => .inl h) (h.state.insert_fresh hXl hXr hvv) upd_dom
        (.compR hC (hvv.mono hAA fun _ _ h _ _ => h))
        (.cons hm (forall₂_stack_mono hl hAA (fun _ _ h => h) (rfl' _ _))) hw hw'⟩

end
