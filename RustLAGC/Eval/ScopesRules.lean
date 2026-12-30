import RustLAGC.Eval.AlphaRules
import RustLAGC.Eval.Scopes

/-!
  The effect of the local rules on the scopes of the open blocks (`evalBase_effect`). See `Scopes.lean`.
-/

/-- The scope of a block that has not been evaluated yet. -/
theorem Plain.withScope {D xs : List LVar} {s : List RStmt} {e : RExp}
    (h : Plain (xs ++ D) (.block s e)) (p : RExp → Bool)
    : Live p D (.e (.block s e xs)) (addScope xs []) := by
  have h := h.live p
  generalize hY : ([] : List (List LVar)) = Y at h
  cases h with
  | block h => obtain rfl : _ = [] := hY.symm; exact .block h
  | expr h h2 => obtain rfl : _ = [] := hY.symm; exact .expr h h2
  | decl h h2 => obtain rfl : _ = [] := hY.symm; exact .decl h h2

/-- A jump or a panic has no open blocks, and it leaves all blocks around it. -/
theorem Live.leaves {p D a Y} (h : Live p D (.e a) Y) (hp : Stop p)
    (ha : (_root_.nextExp a p).1.leavesBlock)
    : Y = [] ∧ ∀ q D', Live q D' (.e (_root_.nextExp a p).1) [] := by
  have h1 : Split _ _ _ _ _ _ := h.nextExp hp
  obtain ⟨D1, Y1, Y2, h1, rfl, -, h2, -⟩ := h1
  rw [h2 ha]
  have h1 := h1 RExp.isValue
  obtain ⟨hret, hbrk⟩ := nextExp_jump_isValue a p
  generalize (_root_.nextExp a p).1 = r at *
  cases r with
  | cont => cases h1; exact ⟨rfl, fun _ _ => .cont⟩
  | panic => cases h1; exact ⟨rfl, fun _ _ => .panic⟩
  | ret a =>
      have ha := hret _ rfl
      cases h1; rename_i h1
      obtain ⟨rfl, _⟩ := h1.of_isValue (q := p) ha
      cases a <;> simp at ha
      exact ⟨rfl, fun _ _ => .ret .v⟩
  | brk l a =>
      have ha := hbrk _ _ rfl
      cases h1; rename_i h1
      obtain ⟨rfl, _⟩ := h1.of_isValue (q := p) ha
      cases a <;> simp at ha
      exact ⟨rfl, fun _ _ => .brk .v⟩
  | _ => simp [RExp.leavesBlock] at ha

/--
  What a local rule does to the redex `r` with the open scopes `Y` in the state `σ`, where `D` are the
  other variables that `r` may use: `τ` is the new part of the trace and `m` the new expression.
-/
inductive Effect (σ : SymState) (D : List LVar) (Y : List (List LVar)) (r : RExp)
    : SymTrace → RExp → Prop where
  /-- Neither the state nor the scopes change. -/
  | silent (h : ∀ q, Live q D (.e m) Y) : Effect σ D Y r (.singleton σ) m
  /-- The variables in `xs` are dropped, the ones in `zs` are declared. -/
  | update (hY : Y = addScope xs []) (h : ∀ q, Live q D (.e m) (addScope zs []))
    (hd : ∀ x, x ∈ σ'.dom ↔ x ∈ σ.dom ∧ x ∉ xs ∨ x ∈ zs)
    (hf : ∀ z ∈ zs, z ∈ xs ∨ z ∉ σ.dom)
    : Effect σ D Y r [.state σ, .state σ'] m
  | panic (hY : Y = []) (h : ∀ q, Live q D (.e m) [])
    : Effect σ D Y r [.event σ .panicEv σ] m
  | inv (hY : Y = []) (hr : r = .call f es)
    : Effect σ D Y r [.event σ (.invEv f i vs) σ] (.get i)
  | ret (hY : Y = []) (hr : r.leavesBlock) (h : ∀ q, Live q D (.e m) [])
    : Effect σ D Y r [.event σ (.retEv v) σ] m
  | comp (hY : Y = []) (hr : r = .get i) (hX : X ∉ σ.dom)
    (h : ∀ q, Live q D (.e m) (addScope [X] []))
    : Effect σ D Y r (SymTrace.compREvX σ i X) m

theorem SymState.dom_removeAll {σ : SymState} {xs : List LVar} {x : LVar}
    : x ∈ (σ.removeAll xs).dom ↔ x ∈ σ.dom ∧ x ∉ xs := by
  rw [SymState.mem_dom, SymState.mem_dom, SymState.find?_removeAll]
  split <;> simp_all

/-- A jump or a panic in a block. -/
theorem Effect.leaves {σ : SymState} {D xs : List LVar} {Y} {s : List RStmt} {e m : RExp}
    {used : Used} {τ : SymTrace}
    (h : Live RExp.isValue (xs ++ D) (.e (RExp.blockHead s e)) Y)
    (hv : (RExp.blockHead s e).isValue = false)
    (hm : (τ, ⟨m⟩) ∈ evalBase σ (.block s e xs) used)
    : Effect σ D (addScope xs Y) (.block s e xs) τ m := by
  rw [evalBase_block hv] at hm
  split at hm
  · obtain ⟨rfl, h2⟩ := h.leaves .value ‹_›
    cases hm
    exact .update (zs := []) rfl (fun q => h2 q D)
      (fun x => by rw [SymState.dom_removeAll]; simp) (by simp)
  · cases hm

theorem Plain.matchArm {σ : SymState} {D : List LVar} {pat : RPat} {v : Val} {e m : RExp}
    {as : List RArm} {used : Used} {τ : SymTrace}
    (h : Plain D (.mtch .panic (⟨pat, e⟩ :: as))) (hD : ∀ x ∈ D, x ∈ σ.dom)
    (hm : (τ, ⟨m⟩) ∈ _root_.matchArm σ v pat e used)
    : Effect σ D [] r τ m := by
  obtain ⟨e₀, hs, h⟩ := h
  cases h with
  | mtch _ h =>
      cases h with
      | @arm _ _ e' _ _ _ _ ha h _ =>
          have hs : e'.isSource := by simp [RExp.isSource] at hs; exact hs.2.1.2
          obtain ⟨Xs, σ', hlen, hfr, hnd, hm, hm'⟩ := hm
          cases hm'
          have snd : (pat.vars.zip Xs).map Prod.snd = Xs := List.map_snd_zip (by omega)
          have body : ∀ zs : List LVar, (∀ u ∈ pat.vars, renVar (pat.vars.zip Xs) u ∈ zs)
              → (∀ u ∉ pat.vars, renVar (pat.vars.zip Xs) u = u)
              → Plain (zs ++ D) (e.renameAll (pat.vars.zip Xs)) := by
            intro zs h1 h2
            refine ⟨e', hs, h.renameAll_left _ ?_ ?_ (by rwa [snd])⟩
            · rintro u v (⟨rfl, hu⟩ | ⟨hu, _, hu'⟩)
              · exact List.mem_append_left _ (h1 u hu)
              · rw [h2 u hu]; exact List.mem_append_right _ hu'
            · rw [snd]
              refine fun X hX => ⟨?_, (hfr X hX).2.2.1⟩
              rintro u v (⟨rfl, hu⟩ | ⟨hu, _, hu'⟩) rfl
              · exact (hfr _ hX).2.1 hu
              · exact (hfr _ hX).1 (hD _ hu')
          rcases pat.vars_cases ha with hp | ⟨x, xs, hp, hx⟩
          · obtain rfl : Xs = [] := by
              rw [hp] at hlen; exact List.length_eq_zero_iff.mp hlen
            simp only [hp, List.zip_nil_left, RPat.renameAll, List.foldl_nil,
              RExp.renameAll]
              at hm body ⊢
            obtain rfl := patMatch_noVars pat hp hm
            exact .update (xs := []) (zs := []) rfl
              (fun q => .block ((body [] (by simp) (by simp [renVar])).live _)) (by simp)
              (by simp)
          · have hall : ∀ y ∈ pat.vars, y = x := by simp [hp]; exact hx
            cases Xs with
            | nil => simp [hp] at hlen
            | cons X Xs =>
                have hX := hfr X (by simp)
                have hXx : X ≠ x := by rintro rfl; exact hX.2.1 (by simp [hp])
                have hz : ∀ q ∈ xs.zip Xs, q.1 = x := fun q hq => hx _ (mem_zip_fst hq)
                have e1 : pat.vars.zip (X :: Xs) = (x, X) :: xs.zip Xs := by rw [hp]; rfl
                obtain ⟨h1, h2⟩ := patMatch_oneVar pat ha hall (by simp [hp]) _ hz hXx σ v
                rw [e1] at hm body ⊢
                rw [h1] at hm
                cases hm
                rw [h2]
                refine .update (xs := []) rfl (fun q => .block ((body _ ?_ ?_).live _)) ?_
                  ?_
                · intro u hu
                  rw [renVar_const _ hz hXx, ite_eq_left (hall u hu)]
                  exact List.mem_map.mpr ⟨u, hu, rfl⟩
                · intro u hu
                  rw [renVar_const _ hz hXx,
                    ite_eq_right (by rintro rfl; exact hu (by simp [hp]))]
                · intro y
                  rw [SymState.dom_insert]
                  simp [hp, -SymState.dom]; grind
                · intro z hz
                  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
                  exact .inr hX.1

theorem evalBase_effect {σ : SymState} {D : List LVar} {Y} {r m : RExp} {used : Used}
    {τ : SymTrace} (H : ∀ q, Live q D (.e r) Y)
    (hD : ∀ x ∈ D, x ∈ σ.dom) (hY : ∀ g ∈ Y, ∀ x ∈ g, x ∈ σ.dom)
    (hm : (τ, ⟨m⟩) ∈ evalBase σ r used)
    : Effect σ D Y r τ m := by
  have h0 := H RExp.isValue
  cases h0 with
  | v | cont | arr _ | tuple _ => cases hm
  | x => cases hm; exact .silent fun _ => .v
  | get =>
      obtain ⟨X, ⟨hX, _⟩, hm⟩ := hm; cases hm; exact .comp rfl rfl hX
        fun _ => .block (xs := [X]) (.x (by simp))
  | panic => cases hm; exact .panic rfl fun _ => .v
  | loop h => cases hm; exact .silent fun _ => .lframe h (h.live _)
  | @not _ a _ _ h =>
      cases a <;> try exact False.elim hm
      cases h
      rename_i v
      cases v <;> try exact False.elim hm
      rename_i b; cases b <;> (cases hm; exact .silent fun _ => .v)
  | @ret _ a _ _ h =>
      cases a <;> try exact False.elim hm
      cases h; cases hm; exact .ret rfl rfl fun _ => .v
  | @brk _ a _ _ _ h => cases hm
  | @enumerate _ a _ _ _ h =>
      cases a <;> try exact False.elim hm
      cases h; cases hm; exact .silent fun _ => .v
  | @tplField _ a _ _ _ h =>
      cases a <;> try exact False.elim hm
      cases h
      rename_i v
      cases v <;> try exact False.elim hm
      simp only [evalBase] at hm
      split at hm
      · cases hm; exact .silent fun _ => .v
      · cases hm
  | @refS _ a _ _ h =>
      cases a <;> try exact False.elim hm
      cases h; obtain ⟨_, _, hm⟩ := hm; cases hm; exact .silent fun _ => .v
  | @refM _ a _ _ h =>
      cases a <;> try exact False.elim hm
      cases h; obtain ⟨_, _, hm⟩ := hm; cases hm; exact .silent fun _ => .v
  | @ife _ a _ _ _ _ h h2 h3 =>
      cases a <;> try exact False.elim hm
      cases h
      rename_i v
      cases v <;> try exact False.elim hm
      rename_i b
      cases b <;> cases hm
      · exact .silent h3.live
      · exact .silent h2.live
  | @lframe _ b a _ _ _ h1 h2 =>
      by_cases ha : a.isValue
      · obtain ⟨rfl, _⟩ := h2.of_isValue (q := RExp.isValue) ha
        cases a <;> simp at ha
        cases hm; exact .silent fun _ => .loop h1
      · rw [evalBase_lframe (by simpa using ha)] at hm
        have key := h2.leaves .value
        split at hm
        · rename_i heq
          obtain ⟨rfl, _⟩ := key (by rw [heq]; rfl)
          split at hm <;> cases hm
          · exact .silent fun _ => .v
          · exact .silent fun _ => .brk .v
        · rename_i heq
          obtain ⟨rfl, _⟩ := key (by rw [heq]; rfl)
          split at hm <;> cases hm
          · exact .silent fun _ => .loop h1
          · exact .silent fun _ => .cont
        · cases hm
  | @mtch _ a _ as _ h1 h2 =>
      cases a <;> try exact False.elim hm
      cases h1
      rcases as with _ | ⟨⟨pat, e⟩, as⟩
      · cases hm
      simp only [evalBase] at hm
      split at hm
      · exact h2.matchArm hD hm
      · cases hm
        refine .silent fun _ => .mtch .v ?_
        obtain ⟨e₀, hs, h⟩ := h2
        cases h with
        | mtch h3 h4 =>
            cases h4 with
            | arm _ _ _ h4 =>
                refine ⟨_, ?_, .mtch h3 h4⟩
                simp only [RExp.isSource, Bool.and_eq_true, List.all_eq_true,
                  List.mem_attach, forall_const, Subtype.forall]
                  at hs ⊢
                exact ⟨hs.1, fun a ha => by
                  have := hs.2 a (List.mem_cons_of_mem _ ha); cases a; exact this⟩
  | @op _ a _ b _ _ o h1 h2 h =>
      by_cases ha : a.isValue
      swap; · cases a <;> first | (exact absurd rfl ha) | (cases o <;> cases hm)
      cases a <;> simp at ha
      rename_i v
      by_cases hb : b.isValue
      swap; · cases b <;> first | (exact absurd rfl hb) | (cases o <;> cases v <;> cases hm)
      cases b <;> simp at hb
      rename_i w
      cases h1; cases h2
      cases o <;> cases v <;> try exact False.elim hm
      all_goals cases w <;> try exact False.elim hm
      all_goals simp only [evalBase] at hm
      all_goals try split at hm
      all_goals cases hm
      all_goals exact .silent fun _ => by constructor
  | @index _ _ a _ b _ h1 h2 h =>
      cases a <;> try exact False.elim hm
      rename_i v
      by_cases hb : b.isValue
      swap; · cases b <;> first | (exact absurd rfl hb) | (cases v <;> cases hm)
      cases b <;> simp at hb
      rename_i w
      cases h1; cases h2
      cases v <;> try exact False.elim hm
      cases w <;> try exact False.elim hm
      simp only [evalBase] at hm
      split at hm
      all_goals cases hm
      all_goals exact .silent fun _ => by constructor
  | @assign _ a _ b _ _ h1 h2 h =>
      cases a <;> try exact False.elim hm
      cases b <;> try exact False.elim hm
      cases h1; cases h2
      cases hm
      refine .update (xs := []) (zs := []) rfl (fun _ => .v) (fun x => ?_) (by simp)
      rw [SymState.dom_insert]
      simp only [List.not_mem_nil, not_false_eq_true, and_true, or_false,
        or_iff_right_iff_imp]
      rintro rfl; exact hD _ ‹_›
  | @call _ es _ _ f h =>
      simp only [evalBase] at hm
      split at hm
      · rename_i vs hvs
        obtain ⟨i, hm⟩ := hm
        cases hm
        have : es.all RExp.isValue := by
          clear H h
          induction es generalizing vs with
          | nil => rfl
          | cons a es ih =>
              rw [List.mapM_cons] at hvs
              cases a <;> simp [RExp.asValue] at hvs
              obtain ⟨ws, hw, _⟩ := Option.bind_eq_some_iff.mp hvs
              simpa using ih ws hw
        exact .inv (h.of_all .value this).1 rfl
      · cases hm
  | @block xs _ a _ _ h =>
      by_cases ha : a.isValue
      · obtain ⟨rfl, _⟩ := h.of_isValue (q := RExp.isValue) ha
        cases a <;> simp at ha
        cases hm
        exact .update (zs := []) rfl (fun _ => .v)
          (fun x => by rw [SymState.dom_removeAll]; simp) (by simp)
      · exact .leaves (s := []) h (by simpa using ha) hm
  | @expr xs _ a _ s e _ h h2 =>
      by_cases ha : a.isValue
      · obtain ⟨rfl, _⟩ := h.of_isValue (q := RExp.isValue) ha
        cases a <;> simp at ha
        cases hm
        exact .silent h2.withScope
      · exact .leaves (s := .expr _ :: _) h (by simpa using ha) hm
  | @decl xs _ a _ x s e _ h h2 =>
      by_cases ha : a.isValue
      · obtain ⟨rfl, _⟩ := h.of_isValue (q := RExp.isValue) ha
        cases a <;> simp at ha
        obtain ⟨X, hX, hm⟩ := hm
        cases hm
        have hxs : ∀ y ∈ xs, y ∈ σ.dom := fun y hy => by
          obtain ⟨g, hg, h⟩ := mem_addScope.mpr (.inl hy)
          exact hY g hg y h
        have h3 : Plain ((xs ++ [X]) ++ D) (.block (s.map (RStmt.rename · x X)) (e.rename x X)) := by
          obtain ⟨e₀, hs, h2⟩ := h2
          have h3 := h2.rename_left x X (S := fun u _ => u ∈ (xs ++ [X]) ++ D)
            (fun u _ hu => by split <;> grind)
            (fun _ hu => ?_) hX.2.1
          · simp only [Syn.rename, RExp.rename, List.map_nil] at h3
            exact ⟨e₀, hs, h3⟩
          · rcases List.mem_cons.mp hu with hu | hu
            · exact hu.symm
            · rcases List.mem_append.mp hu with hu | hu
              · exact absurd (hxs _ hu) hX.1
              · exact absurd (hD _ hu) hX.1
        refine .update rfl h3.withScope (fun y => ?_) fun z hz => ?_
        · rw [SymState.dom_insert]
          have := hxs y
          simp only [List.mem_append, List.mem_singleton]
          grind
        · rcases List.mem_append.mp hz with hz | hz
          · exact .inl hz
          · obtain rfl := List.mem_singleton.mp hz; exact .inr hX.1
      · exact .leaves (s := .decl _ _ :: _) h (by simpa using ha) hm
