import RustLAGC.Structures.Rust.Basic

namespace RExp

@[simp] theorem normalize_preservesVal (val : Val) : (RExp.v val).normalize = RExp.v val := by
  simp [normalize]

theorem normalize_transformsTupleOfVal (es : List RExp) (allVal : es.all isValue) :
  (RExp.tuple es).normalize = RExp.v (Val.tuple (es.map (fun e => e.normalize.asValue.get!))) := by
  simp [normalize]
  simp [*] at allVal
  induction es
  case nil => simp [*]
  case cons e es' ih =>
    simp [*] at allVal
    simp [List.mapM_cons]
    sorry

end RExp
