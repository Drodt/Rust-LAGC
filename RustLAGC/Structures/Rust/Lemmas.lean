import RustLAGC.Structures.Rust.Basic

namespace RExp

@[simp]
theorem normalize_preservesVal (val : Val) : (RExp.v val).normalize = RExp.v val := by
  simp [normalize]

theorem isValue_impliesVal (e : RExp) : e.isValue = ∃ v : Val, e = RExp.v v := by
  induction e <;> simp [*, isValue, asValue]

/-- `mapM asValue` succeeds on a list of values and returns the values. -/
theorem mapM_asValue_of_all_isValue (es : List RExp) (h : es.all isValue)
    : es.mapM asValue = some (es.map (fun e => e.asValue.get!)) := by
  induction es with
  | nil => rfl
  | cons e es' ih => cases e <;> simp_all [List.mapM_cons, isValue, asValue]

theorem normalize_transformsTupleOfNormVal (es : List RExp)
    (allVal : es.all (fun x => x.normalize.isValue))
    : (RExp.tuple es).normalize
      = RExp.v (Val.tuple (es.map (fun e => e.normalize.asValue.get!))) := by
  have h : (es.map normalize).all isValue := by simpa using allVal
  simp [normalize, List.attach_map_val (f := normalize), mapM_asValue_of_all_isValue _ h]

theorem normalize_transformsTupleOfVal (es : List RExp) (allVal : es.all isValue)
    : (RExp.tuple es).normalize
      = RExp.v (Val.tuple (es.map (fun e => e.normalize.asValue.get!))) :=
  normalize_transformsTupleOfNormVal es
  <| List.all_eq_true.mpr
      fun e he => by
        have := List.all_eq_true.mp allVal e he
        cases e <;> simp_all [isValue, asValue]

/-- If every element is a fixpoint of `normalize`, normalizing the elements again changes nothing. -/
private theorem attach_map_normalize_of_fixed (es : List RExp)
    (ih : ∀ e ∈ es, e.normalize.normalize = e.normalize)
    : ((es.attach.map fun ⟨e, _⟩ => e.normalize).attach.map fun ⟨e, _⟩ => e.normalize)
      = es.attach.map fun ⟨e, _⟩ => e.normalize := by
  simp only [List.attach_map_val (f := normalize), List.map_map]
  exact List.map_congr_left ih

@[simp]
theorem normalize_isNormalized (e : RExp) : e.normalize.isNormalized := by
  simp only [isNormalized, decide_eq_true_eq]
  -- functional induction also gives an induction hypothesis for the statements of a block
  induction e
    using normalize.induct (motive1 := fun s => s.normalize.normalize = s.normalize) with
  | case3 es _ _ _ ih | case4 es _ _ ih | case5 es _ _ _ ih | case6 es _ _ ih =>
      rw [normalize]
      dsimp only
      split <;> simp only [normalize, attach_map_normalize_of_fixed es ih, *]
  | case19 _ es ih => simp only [normalize, attach_map_normalize_of_fixed es ih]
  | _ => simp_all [normalize, RStmt.normalize, List.map_congr_left]

end RExp
