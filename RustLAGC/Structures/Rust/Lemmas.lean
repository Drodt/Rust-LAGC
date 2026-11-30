import RustLAGC.Structures.Rust.Basic

namespace RExp

@[simp] theorem normalize_preservesVal (val : Val) : (RExp.v val).normalize = RExp.v val := by
  simp [normalize]

theorem isValue_impliesVal (e : RExp) : e.isValue = ∃ v : Val, e = RExp.v v := by
  induction e <;> simp [*, isValue, asValue]

theorem normalize_transformsTupleOfVal (es : List RExp) (allVal : es.all isValue) :
  (RExp.tuple es).normalize = RExp.v (Val.tuple (es.map (fun e => e.normalize.asValue.get!))) := by
  -- every element is literally `.v val`, so normalizing it does nothing
  have hes : ∀ e ∈ es, ∃ val, e = RExp.v val := by
    intro e he
    have := List.all_eq_true.mp allVal e he
    cases e <;> simp_all [isValue, asValue]
  have hmap : (es.attach.map fun ⟨e, _⟩ => e.normalize) = es := by
    conv => rhs; rw [← List.map_id es, ← List.attach_map_subtype_val es, List.map_map]
    apply List.map_congr_left
    rintro ⟨e, he⟩ -
    obtain ⟨val, rfl⟩ := hes e he
    simp
  have hmapM : ∀ es : List RExp, (∀ e ∈ es, ∃ val, e = RExp.v val) →
      es.mapM asValue = some (es.map (fun e => e.normalize.asValue.get!)) := by
    intro es h
    induction es with
    | nil => rfl
    | cons e es' ih =>
      obtain ⟨val, rfl⟩ := h e List.mem_cons_self
      simp [List.mapM_cons, asValue, ih (fun e he => h e (List.mem_cons_of_mem _ he))]
  simp only [normalize, hmap, hmapM es hes]

theorem normalize_transformsTupleOfNormVal (es : List RExp) (allVal : es.all (fun x => x.normalize.isValue)) :
  (RExp.tuple es).normalize = RExp.v (Val.tuple (es.map (fun e => e.normalize.asValue.get!))) := by
  -- each normalized element is `.v val`
  have hes : ∀ e ∈ es.map normalize, ∃ val, e = RExp.v val := by
    simp only [List.mem_map]
    rintro _ ⟨e, he, rfl⟩
    have := List.all_eq_true.mp allVal e he
    cases h : e.normalize <;> simp_all [isValue, asValue]
  -- `normalize` maps over `es.attach`; this is just `es.map normalize`
  have hmap : (es.attach.map fun ⟨e, _⟩ => e.normalize) = es.map normalize := by
    conv => rhs; rw [← List.attach_map_subtype_val es, List.map_map]
    rfl
  have hmapM : ∀ es : List RExp, (∀ e ∈ es, ∃ val, e = RExp.v val) →
      es.mapM asValue = some (es.map (fun e => e.asValue.get!)) := by
    intro es h
    induction es with
    | nil => rfl
    | cons e es' ih =>
      obtain ⟨val, rfl⟩ := h e List.mem_cons_self
      simp [List.mapM_cons, asValue, ih (fun e he => h e (List.mem_cons_of_mem _ he))]
  simp only [normalize, hmap, hmapM _ hes, List.map_map]
  rfl

end RExp
