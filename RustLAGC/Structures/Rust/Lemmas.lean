import RustLAGC.Structures.Rust.Basic

namespace RExp

@[simp] theorem normalize_preservesVal (val : Val) : (RExp.v val).normalize = RExp.v val := by
  simp [normalize]

theorem isValue_impliesVal (e : RExp) : e.isValue = ∃ v : Val, e = RExp.v v := by
  induction e <;> simp [*, isValue, asValue]

/-- `mapM asValue` succeeds on a list of values and returns the values. -/
theorem mapM_asValue_of_all_isValue (es : List RExp) (h : es.all isValue) :
    es.mapM asValue = some (es.map (fun e => e.asValue.get!)) := by
  induction es with
  | nil => rfl
  | cons e es' ih => cases e <;> simp_all [List.mapM_cons, isValue, asValue]

theorem normalize_transformsTupleOfNormVal (es : List RExp) (allVal : es.all (fun x => x.normalize.isValue)) :
  (RExp.tuple es).normalize = RExp.v (Val.tuple (es.map (fun e => e.normalize.asValue.get!))) := by
  have h : (es.map normalize).all isValue := by simpa using allVal
  simp [normalize, List.attach_map_val (f := normalize), mapM_asValue_of_all_isValue _ h]

theorem normalize_transformsTupleOfVal (es : List RExp) (allVal : es.all isValue) :
  (RExp.tuple es).normalize = RExp.v (Val.tuple (es.map (fun e => e.normalize.asValue.get!))) :=
  normalize_transformsTupleOfNormVal es <| List.all_eq_true.mpr fun e he => by
    have := List.all_eq_true.mp allVal e he
    cases e <;> simp_all [isValue, asValue]

end RExp
