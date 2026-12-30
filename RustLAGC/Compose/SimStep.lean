import RustLAGC.Compose.Simulation
import RustLAGC.Eval.Normalize

/-!
  Similar configurations take similar steps (`Sim.step`), for all rules of the global semantics. Used
  for the proof of Lemma 3.23, (54).
-/

open SymTrace

/-! ### Finitely many names -/

theorem RPat.finite_bids (p : RPat) : ∃ L : List BId, ∀ b, p.containsBId b → b ∈ L := by
  induction p with
  | wild | pv => exact ⟨[], by simp⟩
  | v v => simpa using v.finite_bids
  | or p1 p2 ih1 ih2 =>
      obtain ⟨L1, h1⟩ := ih1
      obtain ⟨L2, h2⟩ := ih2
      exact ⟨L1 ++ L2, by simp; grind⟩

theorem Alpha.finite_bids {V : Val → Val → Prop} {C : CId → CId → Prop}
    {R : LVar → LVar → Prop} {s t : Syn} (h : Alpha V C R s t)
    : ∃ L : List BId, ∀ b, s.containsBId b → b ∈ L := by
  induction h with
  | @v v =>
      obtain ⟨L, h⟩ := v.finite_bids; exact ⟨
        L,
        by simpa [Syn.containsBId, RExp.containsBId]
      ⟩
  | x | get | panic | cont | nil | noArms =>
      exact ⟨[], by simp [Syn.containsBId, RExp.containsBId]⟩
  | not _ ih | refS _ ih | refM _ ih | ret _ ih | loop _ ih | brk _ ih | enumerate _ ih
  | tplField _ ih | arr _ ih | tuple _ ih | call _ ih | block _ _ ih =>
      obtain ⟨L, h⟩ := ih
      exact ⟨L, by simpa [Syn.containsBId, RExp.containsBId] using h⟩
  | ife _ _ _ ih1 ih2 ih3 =>
      obtain ⟨L1, h1⟩ := ih1
      obtain ⟨L2, h2⟩ := ih2
      obtain ⟨L3, h3⟩ := ih3
      exact ⟨L1 ++ L2 ++ L3, by simp [Syn.containsBId, RExp.containsBId] at *; grind⟩
  | mtch _ _ ih1 ih2 =>
      obtain ⟨L1, h1⟩ := ih1
      obtain ⟨L2, h2⟩ := ih2
      refine ⟨L1 ++ L2, fun b hb => ?_⟩
      simp only [Syn.containsBId, RExp.containsBId, Bool.or_eq_true] at h1 h2 hb
      refine List.mem_append.mpr (hb.imp (h1 b) fun hb => h2 b ?_)
      obtain ⟨⟨⟨p, a⟩, ha⟩, _, hb⟩ := List.any_eq_true.mp hb
      exact ⟨⟨p, a⟩, ha, by simpa using hb⟩
  | op _ _ ih1 ih2 | assign _ _ ih1 ih2 | index _ _ ih1 ih2 | lframe _ _ ih1 ih2
  | expr _ _ _ ih1 ih2 | decl _ _ _ ih1 ih2 | cons _ _ ih1 ih2 =>
      obtain ⟨L1, h1⟩ := ih1
      obtain ⟨L2, h2⟩ := ih2
      exact ⟨L1 ++ L2, by simp [Syn.containsBId, RExp.containsBId] at *; grind⟩
  | @arm _ _ _ _ _ pat _ _ _ _ ih1 ih2 =>
      obtain ⟨L1, h1⟩ := ih1
      obtain ⟨L2, h2⟩ := ih2
      obtain ⟨L3, h3⟩ := pat.finite_bids
      exact ⟨L1 ++ L2 ++ L3, by simp [Syn.containsBId] at *; grind⟩

theorem exists_fresh_bid (L : List BId) : ∃ b, b ∉ L := by
  obtain ⟨Xs, h1, _, h2⟩ := exists_fresh (L.map fun ⟨X⟩ => X) 1
  match Xs, h1 with
  | [X], _ => exact ⟨⟨X⟩, fun h => h2 X (by simp) (List.mem_map.mpr ⟨_, h, rfl⟩)⟩

theorem exists_fresh_cid (evs : List EventMarker)
    : ∃ i, ¬ ∃ f vs, .invEv f i vs ∈ evs := by
  suffices ∃ n, ∀ f i vs, .invEv f ⟨i⟩ vs ∈ evs → i < n by
    obtain ⟨n, hn⟩ := this
    exact ⟨⟨n⟩, fun ⟨f, vs, h⟩ => Nat.lt_irrefl n (hn f _ vs h)⟩
  induction evs with
  | nil => exact ⟨0, by simp⟩
  | cons ev evs ih =>
      obtain ⟨n, hn⟩ := ih
      cases ev with
      | invEv g j ws =>
          obtain ⟨j⟩ := j
          refine ⟨n + j + 1, fun f i vs h => ?_⟩
          rcases List.mem_cons.mp h with h | h
          · cases h; omega
          · have := hn f i vs h; omega
      | _ => exact ⟨n, fun f i vs h => hn f i vs (by simpa using h)⟩

section
variable {xs : List LVar} {A A' : LVar → LVar → Prop} {B B' : BId → BId → Prop}
  {C C' : CId → CId → Prop} {σ σ' τ τ' : SymState} {sh sh' : SymTrace}
  {k k' : List ContMarker}

/-- Rules (14) and (15) can always pick a borrow identifier. -/
theorem Sim.fresh_bid (h : Sim xs A B C σ σ' sh sh' k k')
    : ∃ b, σ.containsBId b = false ∧ Config.containsBId ⟨sh, k⟩ b = false := by
  obtain ⟨L1, h1⟩ := σ.finite_bids
  have h2 : ∃ L : List BId, ∀ b, k.any (·.expr.containsBId b) → b ∈ L := by
    have := h.stack
    clear * - this
    induction this with
    | nil => exact ⟨[], by simp⟩
    | cons h _ ih =>
        obtain ⟨L1, h1⟩ := Alpha.finite_bids h
        obtain ⟨L2, h2⟩ := ih
        refine ⟨L1 ++ L2, fun b hb => ?_⟩
        simp only [List.any_cons, Bool.or_eq_true] at hb
        exact List.mem_append.mpr (hb.imp (h1 b) (h2 b))
  have h3 : ∃ L : List BId, ∀ b, sh.returned?.any (·.containsBId b) → b ∈ L := by
    cases sh.returned? with
    | none => exact ⟨[], by simp⟩
    | some v => simpa using v.finite_bids
  obtain ⟨L2, h2⟩ := h2
  obtain ⟨L3, h3⟩ := h3
  obtain ⟨b, hb⟩ := exists_fresh_bid (L1 ++ L2 ++ L3)
  simp only [List.mem_append, not_or] at hb
  refine ⟨
    b,
    Bool.eq_false_iff.mpr fun h => hb.1.1 (h1 b h),
    Bool.eq_false_iff.mpr fun h => ?_
  ⟩
  simp only [Config.containsBId, Bool.or_eq_true] at h
  exact h.elim (fun h => hb.1.2 (h2 b h)) (fun h => hb.2 (h3 b h))

/-- Rules (50) and (52): the evaluation of the top of the stack. -/
theorem Sim.eval {e e' : RExp} (h : Sim xs A B C σ σ' sh sh' (⟨e⟩ :: k) (⟨e'⟩ :: k'))
    (hmode : EvalMode sh) {s : SymTrace} {m : ContMarker}
    (hx : Extend sh (_root_.eval σ e.normalize (Config.used ⟨sh, ⟨e⟩ :: k⟩)) s m)
    : (∃ s' m',
        Extend sh' (_root_.eval σ' e'.normalize (Config.used ⟨sh', ⟨e'⟩ :: k'⟩)) s' m')
      ∧ ∀ s' m',
          Extend sh' (_root_.eval σ' e'.normalize (Config.used ⟨sh', ⟨e'⟩ :: k'⟩)) s' m'
          → ∃ A' B' C' τ τ', Sim xs A' B' C' τ τ' s s' (m :: k) (m' :: k') := by
  obtain ⟨t, ρ, ht, hρ, hs, hw⟩ := hx
  have hstack := h.stack
  rw [List.forall₂_cons] at hstack
  have hr := eval_rel (used := Config.used ⟨sh, ⟨e⟩ :: k⟩)
    (used' := Config.used ⟨sh', ⟨e'⟩ :: k'⟩) h.injA h.injB h.state h.vars
    (SymTrace.containsVar_finite sh') (Alpha.normalize (ValRel.listClosed A B) hstack.1)
    h.symm.fresh_bid
    (fun b hb => by
      rw [RExp.normalize_containsBId] at hb; simp [Config.used, Config.containsBId, hb])
    (fun b hb => by
      rw [RExp.normalize_containsBId] at hb; simp [Config.used, Config.containsBId, hb])
    _ ht
  constructor
  · obtain ⟨i₀, hi₀⟩ := exists_fresh_cid sh'.events
    obtain ⟨⟨t', m'⟩, ht', hi⟩ := hr.1 i₀
    obtain ⟨s', ρ', h1, h2, h3⟩ := h.eval_exists (hr.2 _ ht') hρ hs hw hi hi₀
    exact ⟨s', m', t', ρ', ht', h1, h2, h3⟩
  · rintro s' m' ⟨t', ρ', ht', hρ', hs', hw'⟩
    exact h.eval_step hmode (hr.2 _ ht') hρ hρ' hs hs' hw hw' (by simp) (by simp) hstack.2

/-! ### Rule (51) -/

theorem StRel.insertAll {Xs Xs' : List LVar} {vs vs' : List Val} (hA : Inj A)
    (h : StRel A B σ σ') {V : Val → Val → Prop} (hV : ∀ v w, V v w → ValRel A B v w)
    (hv : List.Forall₂ V vs vs') (hl : Xs.length = vs.length)
    (hl' : Xs'.length = vs'.length) (hn : Xs.Nodup) (hn' : Xs'.Nodup)
    (hX : ∀ X ∈ Xs, ∀ v, ¬ A X v) (hX' : ∀ X ∈ Xs', ∀ u, ¬ A u X)
    : ∃ A' : LVar → LVar → Prop,
        Inj A'
        ∧ (∀ u v, A u v → A' u v)
        ∧ StRel A' B (σ.insertAll Xs vs) (σ'.insertAll Xs' vs')
        ∧ (∀ u v,
            A' u v → A u v ∨ u ∈ (σ.insertAll Xs vs).dom ∧ v ∈ (σ'.insertAll Xs' vs').dom)
        ∧ ∀ p ∈ Xs.zip Xs', A' p.1 p.2 := by
  induction hv generalizing A σ σ' Xs Xs' with
  | nil =>
      obtain rfl := List.length_eq_zero_iff.mp hl
      obtain rfl := List.length_eq_zero_iff.mp hl'
      exact ⟨A, hA, fun _ _ h => h, h, fun _ _ h => .inl h, by simp⟩
  | @cons v v' vs vs' h1 h2 ih =>
      match Xs, Xs' with
      | X :: Xs, X' :: Xs' =>
          rw [List.nodup_cons] at hn hn'
          have hAA := upd_of_fresh (R := A) (hX X (by simp)) (hX' X' (by simp))
          have hl₁ : ∀ Y ∈ Xs, ∀ v, ¬ upd A X X' Y v := by
            rintro Y hY v (⟨rfl, _⟩ | ⟨_, _, h⟩)
            · exact hn.1 hY
            · exact hX Y (by simp [hY]) v h
          have hr₁ : ∀ Y ∈ Xs', ∀ u, ¬ upd A X X' u Y := by
            rintro Y hY u (⟨_, rfl⟩ | ⟨_, _, h⟩)
            · exact hn'.1 hY
            · exact hX' Y (by simp [hY]) u h
          obtain ⟨A', h3, h4, h5, hd, h6⟩ := ih (hA.upd X X') (h.insert_fresh (s := .val v) (s' := .val v')
            (hX X (by simp)) (hX' X' (by simp)) (hV _ _ h1))
            (fun v w h => (hV v w h).mono hAA fun _ _ h _ _ => h) (by simpa using hl) (by simpa using hl')
            hn.2 hn'.2 hl₁ hr₁
          refine ⟨A', h3, fun u v h => h4 u v (hAA u v h), h5, fun u v h => ?_, ?_⟩
          · refine (hd u v h).elim (fun h => ?_) .inr
            rcases h with ⟨rfl, rfl⟩ | ⟨_, _, h⟩
            · exact .inr ⟨SymState.mem_insertAll Xs vs (SymState.dom_insert.mpr (.inl rfl)),
                SymState.mem_insertAll Xs' vs' (SymState.dom_insert.mpr (.inl rfl))⟩
            · exact .inl h
          simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
          exact ⟨h4 _ _ (.inl ⟨rfl, rfl⟩), h6⟩
      | [], _ => simp at hl
      | _, [] => simp at hl'

theorem renVar_zip {par Xs Xs' : List LVar} (hl : Xs.length = par.length)
    (hl' : Xs'.length = par.length) (hX : ∀ X ∈ Xs, X ∉ par) (hX' : ∀ X ∈ Xs', X ∉ par)
    {u : LVar} (hu : u ∈ par)
    : (renVar (par.zip Xs) u, renVar (par.zip Xs') u) ∈ Xs.zip Xs' := by
  have fix : ∀ (par Xs : List LVar) w, w ∉ par → renVar (par.zip Xs) w = w := by
    intro par
    induction par with
    | nil => intros; rfl
    | cons p par ih =>
        intro Xs w hw
        cases Xs with
        | nil => rfl
        | cons X Xs =>
            simp only [List.mem_cons, not_or] at hw
            have := ih Xs w hw.2
            simpa [renVar, hw.1] using this
  induction par generalizing Xs Xs' with
  | nil => simp at hu
  | cons p par ih =>
      match Xs, Xs' with
      | X :: Xs, X' :: Xs' =>
          have e : ∀ X Xs, renVar ((p :: par).zip (X :: Xs)) u
              = renVar (par.zip Xs) (if u = p then X else u) := fun _ _ => rfl
          rw [e, e]
          simp only [List.mem_cons, not_or, forall_eq_or_imp] at hX hX'
          by_cases hp : u = p
          · rw [ite_eq_left hp, ite_eq_left hp, fix _ _ _ hX.1.2, fix _ _ _ hX'.1.2]; simp
          · rw [ite_eq_right hp, ite_eq_right hp]
            exact List.mem_cons_of_mem _ (ih (by simpa using hl) (by simpa using hl')
              (fun X h => (hX.2 X h).2) (fun X h => (hX'.2 X h).2) (by simpa [hp] using hu))
      | [], _ => simp at hl
      | _, [] => simp at hl'

theorem Sim.call {P : RProg} (hP : P.wf) (h : Sim xs A B C σ σ' sh sh' k k') {foo : RFunc}
    (hf : foo ∈ P.main :: P.foo) {s : SymTrace} {m : ContMarker}
    (hx : Extend sh (evalFn σ foo (Config.used ⟨sh, k⟩)) s m)
    : (∃ s' m', Extend sh' (evalFn σ' foo (Config.used ⟨sh', k'⟩)) s' m')
      ∧ ∀ foo' ∈ P.main :: P.foo,
          ∀ s' m',
            Extend sh' (evalFn σ' foo' (Config.used ⟨sh', k'⟩)) s' m'
            → ∃ A' B' C' τ τ', Sim xs A' B' C' τ τ' s s' (m :: k) (m' :: k') := by
  have hc := last_isConcrete h.wf h.lastState
  have hc' := last_isConcrete h.wf' h.lastState'
  have hall : ∀ (Xs : List LVar) (σ : SymState), Xs.all (¬σ.dom.contains ·) ↔ ∀ X ∈ Xs, X ∉ σ.dom := by
    simp [-SymState.dom]
  have hnl : ∀ {X}, sh.containsVar X = false → ∀ v, ¬ A X v := fun h1 v hv => by
    rw [(h.vars _ v hv).1] at h1; cases h1
  have hnr : ∀ {X}, sh'.containsVar X = false → ∀ u, ¬ A u X := fun h1 u hu => by
    rw [(h.vars u _ hu).2] at h1; cases h1
  obtain ⟨t, ρ, ⟨i, Xs, hl, hX, hn, hXf, heq⟩, hρ, hs, hw⟩ := hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hl : Xs.length = foo.par.length := by simpa using hl
  have hX : ∀ X ∈ Xs, X ∉ σ.dom := (hall _ _).mp hX
  obtain ⟨vs, hev, hlv, rfl⟩ := invR_elim h.lastState hc hX hn hρ hs hw
  have hp := (wf_event_iff.mp hw).2.2.2
  rw [SymTrace.events_base, h.panic] at hp
  obtain ⟨i', vs', hev', hi, hv⟩
      : ∃ i' vs',
          sh'.events.getLast? = some (.invEv foo.iden i' vs')
          ∧ C i i'
          ∧ List.Forall₂ (ValRel A B) vs vs' := by
    have := h.lastEv
    rw [hev] at this
    generalize sh'.events.getLast? = o at this
    cases this with
    | inv hi hv => exact ⟨_, _, rfl, hi, hv⟩
  constructor
  · obtain ⟨L, hL⟩ := SymTrace.containsVar_finite sh'
    obtain ⟨Xs', h1, h2, h3⟩ := exists_fresh (σ'.dom ++ foo.par ++ foo.exp.declVars ++ L) foo.par.length
    simp only [List.mem_append, not_or] at h3
    obtain ⟨s', ρ', h4, h5, h6⟩ := invR_intro (Xs := Xs') h.lastState' (fun X hX => (h3 X hX).1.1.1) h2
      (by rw [← hv.length_eq, ← hlv, hl, h1]) h.wf' hev' hp
    exact ⟨s', _, _, ρ', ⟨i', Xs', by simpa using h1, (hall _ _).mpr fun X hX => (h3 X hX).1.1.1, h2,
      fun X hX => ⟨(h3 X hX).1.1.2, (h3 X hX).1.2,
        Bool.eq_false_iff.mpr ((h3 X hX).2 ∘ hL X)⟩, rfl⟩, h4, h5, h6⟩
  · rintro foo' hf' s' m' ⟨t', ρ', ⟨j, Xs', hl', hX', hn', hXf', heq⟩, hρ', hs', hw'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hl' : Xs'.length = foo'.par.length := by simpa using hl'
    have hX' : ∀ X ∈ Xs', X ∉ σ'.dom := (hall _ _).mp hX'
    obtain ⟨ws, hev₂, hlv', rfl⟩ := invR_elim h.lastState' hc' hX' hn' hρ' hs' hw'
    rw [hev'] at hev₂
    injection hev₂ with hev₂
    injection hev₂ with h1 h2 h3
    subst h2 h3
    obtain rfl : foo = foo' := by
      have key
          : ∀ l : List RFunc,
              (l.map RFunc.iden).noDups → ∀ f ∈ l, ∀ g ∈ l, f.iden = g.iden → f = g := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
            intro hn f hf g hg hfg
            simp only [List.map_cons, List.noDups, decide_eq_true_eq,
              List.contains_iff_mem, List.mem_map, not_exists, not_and]
              at hn
            rcases List.mem_cons.mp hf with rfl | hf₁ <;> rcases List.mem_cons.mp hg with rfl | hg₁
            · rfl
            · exact absurd hfg.symm (hn.1 g hg₁)
            · exact absurd hfg (hn.1 f hf₁)
            · exact ih hn.2 f hf₁ g hg₁ hfg
      exact key _ hP.2.1 _ hf _ hf' (by assumption)
    obtain ⟨A', hA', hAA, hst, hd, hz⟩ := h.state.insertAll h.injA (fun _ _ h => h) hv hlv hlv' hn hn'
      (fun X hX => hnl (hXf X hX).2.2) (fun X hX => hnr (hXf' X hX).2.2)
    refine ⟨
      A',
      B,
      C,
      _,
      _,
      h.addEvent hA' hAA h.injC (fun _ _ h => h) (fun _ _ h => .inl h) hst hd
        (.invR hi (hv.imp fun _ _ h => h.mono hAA fun _ _ h _ _ => h))
        (.cons (.block ?_ ?_)
          (forall₂_stack_mono h.stack hAA (fun _ _ h => h) (fun _ _ h _ _ => h)))
        hw hw'
    ⟩
    · exact List.forall₂_iff_zip.mpr ⟨hl.trans hl'.symm, fun h => hz _ h⟩
    have hb : foo.exp.varsBound foo.par := List.all_eq_true.mp hP.2.2.2.2.1 foo hf
    have hso : foo.exp.isSource := List.all_eq_true.mp hP.2.2.2.2.2 foo hf
    have hz₁ : (foo.par.zip Xs).map Prod.snd = Xs := List.map_snd_zip (by omega)
    have hz₂ : (foo.par.zip Xs').map Prod.snd = Xs' := List.map_snd_zip (by omega)
    refine Alpha.renameAll_both (R := fun u v => u = v ∧ u ∈ foo.par)
      (.of_source (fun v hv => .refl_source v hv) _ _ hb hso _ fun x hx => ⟨rfl, hx⟩) ?_
      ?_ ?_ (by rwa [hz₁]) (by rwa [hz₂])
    · rintro u _ ⟨rfl, hu⟩
      exact hz _ (renVar_zip hl hl' (fun X h => (hXf X h).1) (fun X h => (hXf' X h).1) hu)
    · rw [hz₁]
      exact fun X hX => ⟨by rintro u v ⟨_, hu⟩ rfl; exact (hXf _ hX).1 hu, (hXf X hX).2.1⟩
    · rw [hz₂]
      exact fun X hX => ⟨by rintro u v ⟨rfl, hu⟩ rfl; exact (hXf' _ hX).1 hu, (hXf' X hX).2.1⟩

/-! ### The rule for panics -/

theorem Alpha.openScopes {V : Val → Val → Prop} {C : CId → CId → Prop}
    {R : LVar → LVar → Prop} {s t : Syn} (h : Alpha V C R s t)
    : List.Forall₂ R s.openScopes t.openScopes := by
  induction h <;> simp only [Syn.openScopes, RExp.openScopes] at *
  case op ih1 ih2 | assign ih1 ih2 | index ih1 ih2 => exact forall₂_append ih1 ih2
  case block hx _ ih | expr hx _ _ ih _ | decl hx _ _ ih _ => exact forall₂_append hx ih
  case cons ih1 ih2 => simpa using forall₂_append ih1 ih2
  all_goals first | exact .nil | simp_all

theorem Sim.openScopes (h : Sim xs A B C σ σ' sh sh' k k')
    : List.Forall₂ A (openScopes k) (openScopes k') := by
  have := h.stack
  clear h
  induction this with
  | nil => exact .nil
  | cons h _ ih =>
      simp only [_root_.openScopes, List.flatMap_cons]
      exact forall₂_append (Alpha.openScopes h) ih

theorem ValRel.eq_unit {A : LVar → LVar → Prop} {B : BId → BId → Prop} {v : Val}
    (h : ValRel A B v (.tuple []))
    : v = .tuple [] := by
  cases v with
  | tuple vs =>
      cases vs with
      | nil => rfl
      | cons => simp at h
  | _ => simp at h

theorem Sim.eq_unit (h : Sim xs A B C σ σ' sh sh' k k') (hk : k' = [⟨.unit⟩])
    : k = [⟨.unit⟩] := by
  have h := h.stack
  subst hk
  obtain ⟨⟨e⟩, _, h1, h2, rfl⟩ := List.forall₂_cons_right_iff.mp h
  cases h2
  cases h1 with
  | v h => rw [ValRel.eq_unit h]; rfl

/-! ### All rules -/

/--
  If a configuration can take a step, then so can every similar configuration, and all of its steps lead
  to a similar configuration.
-/
theorem Sim.step {P : RProg} (hP : P.wf) (h : Sim xs A B C σ σ' sh sh' k k')
    {s : SymTrace} {l : List ContMarker} (hs : Step P ⟨sh, k⟩ ⟨s, l⟩)
    : (∃ d', Step P ⟨sh', k'⟩ d')
      ∧ ∀ s' l',
          Step P ⟨sh', k'⟩ ⟨s', l'⟩
          → ∃ A' B' C' τ τ', Sim xs A' B' C' τ τ' s s' l l' := by
  have last : ∀ {sh : SymTrace} {σ τ : SymState}, sh.last? = some σ → sh.last? = some τ → τ = σ :=
    fun h h' => Option.some.inj (h'.symm.trans h)
  have hrun := h.running_eq
  cases hs with
  | eval hl hr hx =>
      cases last h.lastState hl
      obtain ⟨⟨e'⟩, k₁', hm, hk, rfl⟩ := List.forall₂_cons_left_iff.mp h.stack
      have hr' : sh'.running := by rwa [← hrun]
      obtain ⟨⟨s', m', h1⟩, h2⟩ := h.eval (.inl hr) hx
      refine ⟨⟨_, .eval h.lastState' hr' h1⟩, fun s' l' hs' => ?_⟩
      cases hs' with
      | eval hl' _ hx' => cases last h.lastState' hl'; exact h2 _ _ hx'
      | call _ _ hx' =>
          obtain ⟨_, _, _, h3⟩ := hx'.invoked
          simp [SymTrace.running, h3, -SymTrace.events] at hr'
      | ret _ hr₂ _ => rw [not_running_of_returned hr₂] at hr'; cases hr'
      | panic _ hp _ _ => simp [SymTrace.running, hp, -SymTrace.events] at hr'
  | call hl hf hx =>
      cases last h.lastState hl
      obtain ⟨⟨s', m', h1⟩, h2⟩ := h.call hP hf hx
      refine ⟨⟨_, .call h.lastState' hf h1⟩, fun s' l' hs' => ?_⟩
      obtain ⟨_, _, _, h3⟩ := h1.invoked
      cases hs' with
      | eval _ hr' _ => simp [SymTrace.running, h3, -SymTrace.events] at hr'
      | call hl' hf' hx' => cases last h.lastState' hl'; exact h2 _ hf' _ _ hx'
      | ret _ hr₂ _ => simp [SymTrace.returned?, h3, -SymTrace.events] at hr₂
      | panic _ hp _ _ => rw [h3] at hp; cases hp
  | ret hl hr hx =>
      cases last h.lastState hl
      obtain ⟨_, _, _, hk, rfl⟩ := List.forall₂_cons_left_iff.mp h.stack
      obtain ⟨⟨e'⟩, k₁', hm, hk', rfl⟩ := List.forall₂_cons_left_iff.mp hk
      obtain ⟨v', hr', _⟩ := h.returned hr
      have h0 := { h with stack := hk }
      obtain ⟨⟨s', m', h1⟩, h2⟩ := Sim.eval h0 (.inr ⟨_, hr⟩) hx
      refine ⟨⟨_, .ret h.lastState' hr' h1⟩, fun s' l' hs' => ?_⟩
      cases hs' with
      | eval _ hr₂ _ => rw [not_running_of_returned hr'] at hr₂; cases hr₂
      | call _ _ hx' =>
          obtain ⟨_, _, _, h3⟩ := hx'.invoked
          simp [SymTrace.returned?, h3, -SymTrace.events] at hr'
      | ret hl' _ hx' => cases last h.lastState' hl'; exact h2 _ _ hx'
      | panic _ hp _ _ => simp [SymTrace.returned?, hp, -SymTrace.events] at hr'
  | panic hl hp hk hw =>
      cases last h.lastState hl
      have hp' : sh'.events.getLast? = some .panicEv := by
        have := h.lastEv
        rw [hp] at this
        generalize sh'.events.getLast? = o at this
        cases this; rfl
      have hc' := last_isConcrete h.wf' h.lastState'
      refine ⟨
        ⟨
          _,
          .panic h.lastState' hp' (fun h' => hk (h.eq_unit h'))
            (wf_state_iff.mpr ⟨h.wf', SymState.removeAll_isConcrete _ hc'⟩)
        ⟩,
        fun s' l' hs' => ?_
      ⟩
      cases hs' with
      | eval _ hr _ => simp [SymTrace.running, hp', -SymTrace.events] at hr
      | call _ _ hx' =>
          obtain ⟨_, _, _, h3⟩ := hx'.invoked
          rw [h3] at hp'; cases hp'
      | ret _ hr _ => simp [SymTrace.returned?, hp', -SymTrace.events] at hr
      | panic hl' _ _ hw' =>
          cases last h.lastState' hl'
          exact ⟨
            A,
            B,
            C,
            _,
            _,
            h.addState h.injA (fun _ _ h => h)
              (h.state.removeAll h.injA h.openScopes) (fun _ _ h => .inl h)
              (.cons (.v (by simp [ValRel, ValsRel])) .nil) hw hw'
          ⟩

/-! ### Maximal runs -/

/-- `Sim` for some relations between the names. -/
def Similar (xs : List LVar) (c d : Config) : Prop :=
  ∃ A B C σ τ, Sim xs A B C σ τ c.sh d.sh c.k d.k

theorem Similar.step {P : RProg} (hP : P.wf) {c c' d : Config} (h : Similar xs c c')
    (hs : Step P c d)
    : (∃ d', Step P c' d') ∧ ∀ d', Step P c' d' → Similar xs d d' := by
  obtain ⟨_, _, _, _, _, h⟩ := h
  exact ⟨(h.step hP hs).1, fun d' hs' => (h.step hP hs).2 _ _ hs'⟩

theorem Similar.symm {c d : Config} (h : Similar xs c d) : Similar xs d c := by
  obtain ⟨_, _, _, _, _, h⟩ := h
  exact ⟨_, _, _, _, _, h.symm⟩

/-- Every configuration `init σ e` is similar to itself, if its names come from `σ`. -/
theorem Similar.init {e : RExp} {σ : SymState} (hc : σ.isConcrete)
    (he : e.varsBound σ.dom) (hs : e.isSource) (hσ : σ.refsBound)
    : Similar σ.dom (.init σ e) (.init σ e) := by
  refine ⟨fun u v => u = v ∧ u ∈ σ.dom, Eq, fun _ _ => False, σ, σ, ?_⟩
  have hw : _root_.wf (singleton σ) := wf_iff.mpr ⟨by simpa [SymTrace.singleton, TraceElem.ok] using hc, rfl⟩
  refine {
    injA :=
      ⟨by rintro a b b' ⟨rfl, _⟩ ⟨rfl, _⟩; rfl, by rintro a a' b ⟨rfl, _⟩ ⟨rfl, _⟩; rfl⟩
    injB := ⟨by rintro a b b' rfl rfl; rfl, by rintro a a' b rfl rfl; rfl⟩
    injC := ⟨fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
    same := fun x hx => ⟨rfl, hx⟩
    vars := by
      have : ∀ u ∈ σ.dom, SymTrace.containsVar (singleton σ) u := fun u hu =>
        (SymTrace.containsVar_state [] σ u).mpr (.inr hu)
      rintro u _ ⟨rfl, hu⟩
      exact ⟨this u hu, this u hu⟩
    lastState := rfl
    lastState' := rfl
    state := ⟨?_, fun u hu => ⟨u, rfl, hu⟩, fun u hu => ⟨u, rfl, hu⟩⟩
    stack :=
      .cons (.of_source (fun v hv => .refl_source v hv) _ _ he hs _ fun x hx => ⟨rfl, hx⟩)
        .nil
    wf := hw
    wf' := hw
    trace := .cons ⟨rfl, fun _ _ _ => .refl σ _⟩ .nil
    ids := fun _ _ h => h.elim
    ids' := fun _ _ h => h.elim
    lastEv := .none
    panic := .rfl
  }
  rintro u _ ⟨rfl, hu⟩
  obtain ⟨s, h⟩ := SymState.mem_dom.mp hu
  refine .inr ⟨s, s, h, h, ?_⟩
  cases s with
  | sym => trivial
  | val v =>
      refine ValRel.refl v (fun x hx => ⟨rfl, ?_⟩) fun _ _ => rfl
      have h1 := (SymState.find_noDups σ u _).mp h
      have h2 := List.all_eq_true.mp hσ (.val v) (List.mem_map.mpr ⟨_, h1, rfl⟩)
      simpa [-SymState.dom] using List.all_eq_true.mp h2 x hx

/-- Similar configurations have equal traces, with one renaming of the call identifiers. -/
theorem Similar.eqModR {c d : Config} (h : Similar xs c d)
    : ∃ r : Renaming,
        r.bijective
        ∧ ∀ i : Nat, Option.Rel (TraceElem.eqModR r.call xs) c.sh[i]? d.sh[i]? := by
  obtain ⟨A, B, C, _, _, h⟩ := h
  have hL : ∃ L : List CId, ∀ i j, C i j → i ∈ L := by
    refine ⟨c.sh.events.filterMap fun | .invEv _ i _ => some i | _ => none, fun i j hij => ?_⟩
    obtain ⟨f, vs, hm⟩ := h.ids i j hij
    exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩
  obtain ⟨L, hL⟩ := hL
  obtain ⟨f, g, h1, h2, h3⟩ := exists_perm h.injC L
  have hr : (Renaming.mk id id id id f g).bijective :=
    Renaming.bijective_of_inv (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h1 h2
  refine ⟨_, hr, fun i => ?_⟩
  have ht := h.trace.imp fun _ _ h => h.2 _ hr fun i j hij => h3 i (hL i j hij) j hij
  clear * - ht
  generalize c.sh = l, d.sh = l' at ht
  revert i
  induction ht with
  | nil => intro i; simp
  | cons h _ ih =>
      intro i
      cases i with
      | zero => exact .some h
      | succ i => simpa using ih i

/-- Two maximal finite runs from similar configurations end in similar configurations. -/
theorem Similar.final {P : RProg} (hP : P.wf) {c c' d d' : Config} (h : Similar xs c c')
    (hs : Steps P c d) (hf : Final P d) (hs' : Steps P c' d') (hf' : Final P d')
    : Similar xs d d' := by
  induction hs using Relation.ReflTransGen.head_induction_on generalizing c' with
  | refl =>
      rcases hs'.cases_head with rfl | ⟨b', h1, _⟩
      · exact h
      · obtain ⟨b, hb⟩ := (h.symm.step hP h1).1
        exact absurd hb (hf b)
  | head h1 _ ih =>
      rcases hs'.cases_head with rfl | ⟨b', h2, h3⟩
      · obtain ⟨b, hb⟩ := (h.step hP h1).1
        exact absurd hb (hf' b)
      · exact ih ((h.step hP h1).2 _ h2) h3

theorem Similar.infinite {P : RProg} (hP : P.wf) {r r' : Nat → Config}
    (h : Similar xs (r 0) (r' 0)) (hr : ∀ n, Step P (r n) (r (n + 1)))
    (hr' : ∀ n, Step P (r' n) (r' (n + 1)))
    : ∀ n, Similar xs (r n) (r' n)
  | 0 => h
  | n + 1 => ((Similar.infinite hP h hr hr' n).step hP (hr n)).2 _ (hr' n)

/-- A finite maximal run and an infinite run do not start in similar configurations. -/
theorem Similar.not_final {P : RProg} (hP : P.wf) {c d : Config} {r : Nat → Config}
    {n : Nat} (h : Similar xs c (r n)) (hs : Steps P c d) (hf : Final P d)
    (hr : ∀ n, Step P (r n) (r (n + 1)))
    : False := by
  induction hs using Relation.ReflTransGen.head_induction_on generalizing n with
  | refl =>
      obtain ⟨b, hb⟩ := (h.symm.step hP (hr n)).1
      exact hf b hb
  | head h1 _ ih => exact ih ((h.step hP h1).2 _ (hr n))

/-- If `σ` is not concrete, then no rule applies: the trace after the step would contain `σ`. -/
theorem Step.init_isConcrete {P : RProg} {e : RExp} {σ : SymState} {d : Config}
    (h : Step P (.init σ e) d)
    : σ.isConcrete := by
  have key : ∀ {T s m}, Extend (singleton σ) T s m → σ.isConcrete := by
    rintro T s m ⟨τ, ρ, _, _, hs, hw⟩
    have hw := (wf_iff.mp hw).1
    have hl : (singleton σ).getLast? = some (.state σ) := rfl
    generalize ρ.applyOnTrace τ = b at hs
    unfold chop at hs
    rw [hl] at hs
    match b with
    | [] => cases hs
    | .state σ' :: _ =>
        dsimp only at hs
        split at hs <;> cases hs
        exact hw (.state σ) (by simp)
    | .event σ' ev τ' :: _ =>
        dsimp only at hs
        by_cases hb : (σ == σ') = true
        case neg => rw [ite_eq_right hb] at hs; cases hs
        rw [ite_eq_left hb] at hs
        cases hs
        have h1 := (hw (.event σ' ev τ') (by simp)).1
        rw [SymState.isConcrete_iff] at h1 ⊢
        intro x hx
        have he : σ'.extends σ := by
          change decide _ = true at hb
          exact (decide_eq_true_eq.mp hb).2.2
        have h2 := (SymState.extends_iff _ _).mp he x .sym ((SymState.find_noDups _ _ _).mp hx)
        exact h1 x ((SymState.find_noDups _ _ _).mpr h2)
  cases h with
  | eval _ _ h => exact key h
  | call _ _ h => exact key h
  | panic _ hp => simp at hp

end
