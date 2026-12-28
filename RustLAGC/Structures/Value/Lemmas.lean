import RustLAGC.Structures.Value.Basic

@[elab_as_elim, induction_eliminator]
def Val.induction {motive : Val -> Sort v}
    (b : ∀ bl : Bool, motive (Val.b bl))
    (z : ∀ z : Int, motive (Val.z z))
    (refS : ∀ p : Place, ∀ bid: BId, motive (Val.refS p bid))
    (refM : ∀ p : Place, ∀ bid: BId, motive (Val.refM p bid))
    (tuple : ∀ vs : List Val, (∀ v ∈ vs, motive v) → motive (Val.tuple vs))
    (arr : ∀ vs : List Val, (∀ v ∈ vs, motive v) → motive (Val.arr vs))
    --(all_struct : ∀ x : LVar, ∀ fs : List (String × Val), (∀ f ∈ fs, motive f.snd) → motive (Val.struct x fs))
    (v : Val)
    : motive v :=
  match v with
  | .b bl => b bl
  | .z n => z n
  | .refS p bid => refS p bid
  | .refM p bid => refM p bid
  | .tuple vs => tuple vs fun x _ => @induction motive b z refS refM tuple arr x
  | .arr vs => arr vs fun x _ => @induction motive b z refS refM tuple arr x
  --| .struct s fs => all_struct s fs fun x _ => @induction motive all_b all_z all_ref_s all_ref_m all_tuple all_arr all_struct x.snd

@[simp]
theorem Renaming.inv_bij (r : Renaming) (bij : r.bijective) : r.inv.bijective := by
  obtain ⟨-, vsurj, -, bsurj, vinv, binv, -, csurj, cinv⟩ := bij
  have hv : ∀ x, r.var (r.varInv x) = x := fun x => by obtain ⟨x', rfl⟩ := vsurj x; rw [vinv]
  have hb : ∀ b, r.borrow (r.borrowInv b) = b := fun b => by obtain ⟨b', rfl⟩ := bsurj b; rw [binv]
  have hc : ∀ c, r.call (r.callInv c) = c := fun c => by obtain ⟨c', rfl⟩ := csurj c; rw [cinv]
  exact ⟨fun x y h => by rw [← hv x, ← hv y]; exact congrArg r.var h, fun x => ⟨r.var x, vinv x⟩,
    fun x y h => by rw [← hb x, ← hb y]; exact congrArg r.borrow h, fun b => ⟨r.borrow b, binv b⟩,
    hv, hb, fun x y h => by rw [← hc x, ← hc y]; exact congrArg r.call h,
    fun c => ⟨r.call c, cinv c⟩, hc⟩

theorem Place.rename_id (p : Place) : p.rename (fun x => x) = p := by
  induction p <;> simp [*]

theorem Place.rename_inv (p : Place) (r : Renaming) (r_bij : r.bijective)
    : (p.rename r.var).rename r.varInv = p := by
  induction p <;> simp_all [r_bij.2.2.2.2.1]

theorem Place.rename_compose (p : Place) (r1 r2 : Renaming)
    : (p.rename r1.var).rename r2.var = p.rename (r1.compose r2).var := by
  induction p <;> simp [*]

theorem Val.rename_id (v : Val)
    : v.rename Renaming.id = v := by
  induction v using Val.induction with
  | tuple vs ih | arr vs ih => simpa using (List.map_congr_left ih).trans (List.map_id vs)
  | _ => simp [Place.rename_id]

theorem Val.rename_inv (v : Val) (r : Renaming) (r_bij : r.bijective)
    : (v.rename r).rename r.inv = v := by
  induction v using Val.induction with
  | tuple vs ih | arr vs ih =>
      simpa [Function.comp_def] using (List.map_congr_left ih).trans (List.map_id vs)
  | _ => simp [Place.rename_inv _ r r_bij, r_bij.2.2.2.2.2.1]

theorem Val.rename_compose (v : Val) (r1 r2 : Renaming)
    : (v.rename r1).rename r2 = v.rename (r1.compose r2) := by
  induction v using Val.induction <;> simp_all [Place.rename_compose]

theorem SVal.rename_id (sv : SVal)
    : sv.rename Renaming.id
      = sv := by
  induction sv <;> simp [*, Val.rename_id]

theorem renameOptVal_id (o : Option SVal)
    : renameOptVal o Renaming.id
      = o := by
  rcases o with _ | sv
  · rfl
  · simp only [renameOptVal, SVal.rename_id]

theorem renameOptVal_compose (o : Option SVal) (r1 r2 : Renaming)
    : renameOptVal (renameOptVal o r1) r2 = renameOptVal o (r1.compose r2) := by
  rcases o with _ | _ | v <;> simp [Val.rename_compose]

theorem Renaming.compose_bij (r1 r2 : Renaming) (h1 : r1.bijective) (h2 : r2.bijective)
    : (r1.compose r2).bijective := by
  obtain ⟨vi1, vs1, bi1, bs1, vv1, bb1, ci1, cs1, cc1⟩ := h1
  obtain ⟨vi2, vs2, bi2, bs2, vv2, bb2, ci2, cs2, cc2⟩ := h2
  refine ⟨fun a b h => vi1 _ _ (vi2 _ _ h), fun y => ?_, fun a b h => bi1 _ _ (bi2 _ _ h),
    fun y => ?_, fun x => by simp [vv1, vv2], fun x => by simp [bb1, bb2],
    fun a b h => ci1 _ _ (ci2 _ _ h), fun y => ?_, fun x => by simp [cc1, cc2]⟩
  · obtain ⟨a1, rfl⟩ := vs2 y
    exact (vs1 a1).imp fun _ h => by simp [h]
  · obtain ⟨a1, rfl⟩ := bs2 y
    exact (bs1 a1).imp fun _ h => by simp [h]
  · obtain ⟨a1, rfl⟩ := cs2 y
    exact (cs1 a1).imp fun _ h => by simp [h]
