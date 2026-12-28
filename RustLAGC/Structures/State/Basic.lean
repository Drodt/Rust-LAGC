import RustLAGC.Data.AssocList
import RustLAGC.Structures.Value.Basic

open SVal

/--
  Symbolic state is a list of mappings Var → SVal
  Consider the usage of list-specific operations like `map` via `toList`
-/
structure SymState where
  list : _root_.AssocList LVar SVal
  noDups : list.noDups

namespace SymState

@[simp] def empty : SymState := ⟨[].toAssocList, by simp [*]⟩

@[simp] def toList (σ : SymState) := σ.list.toList

@[simp] def find? (σ : SymState) (x : LVar) : Option SVal := σ.list.find? x

@[simp] def find! (σ : SymState) (x : LVar) : SVal := (σ.list.find? x).get!

@[simp] def all (σ : SymState) := σ.list.all

@[simp]
def insert (σ : SymState) (x : LVar) (sv : SVal) : SymState :=
  ⟨σ.list.insert x sv, σ.list.insert_preserves_noDups x sv σ.noDups⟩

/--
  State update
-/
@[simp]
def updateVar (σ : SymState) (x : LVar) (v : SVal) : SymState := σ.insert x v

-- TODO: Consider cases with arrays, tuples, strcuts, enums (p.2)
-- Not trivial, requires wild typing stuff
--def SymState.updatePlace (σ : SymState) (u : Place × SVal) : SymState := match σ with
--  | .nil => sorry
--  | .cons x y xys => sorry

/--
  Symbolic variables of a symbolic state
-/
@[simp]
def symb (σ : SymState) : List LVar :=
  (σ.list.toList.filter (fun p => p.snd == sym)).map (fun c => c.fst)

/--
  Domain of a symbolic state
-/
@[simp]
def dom (σ : SymState) : List LVar :=
  σ.list.toList.map fun x => x.fst

@[simp]
def introSymVars (σ : SymState) (Xs : List LVar) : SymState :=
  Xs.foldl (fun σ => fun X => σ.updateVar X SVal.sym) σ

@[simp]
def range (σ : SymState) : List SVal :=
  σ.list.toList.map fun x => x.snd

@[simp] def isConcrete (σ : SymState) : Bool := σ.symb.isEmpty

@[simp] def containsVar (σ : SymState) (x : LVar) := ¬(σ.dom.contains x)

@[simp]
def containsBId (σ : SymState) (b : BId) :=
  σ.range.any (fun x => x.containsBId b)

/-- References in the state only refer to variables of the state, i.e. no reference is dangling. -/
@[simp]
def refsBound (σ : SymState) : Bool :=
  σ.range.all
    fun
    | .sym => true
    | .val v => v.refVars.all (· ∈ σ.dom)

@[simp]
def removeAll (σ : SymState) (xs : List LVar) : SymState :=
  ⟨
    (σ.list.toList.filter (fun p => ¬ p.1 ∈ xs)).toAssocList,
    by
      obtain ⟨l, nd⟩ := σ
      induction l with
      | nil => simp [*]
      | cons x sv σl' ih =>
          simp [*, List.filter]
          split
          case h_1 _ h =>
            simp [*]
            apply And.intro
            case left =>
              intro x' sv' x'_in_σl' x'_not_in_xs x'_eq_x
              simp [*] at nd
              let nd' := nd.left x' sv' x'_in_σl'
              simp [*] at x'_eq_x
            case right =>
              simp [*] at ih nd
              exact ih nd.right
          case h_2 _ h =>
            simp [*] at ih nd
            exact ih nd.right
  ⟩

end SymState

instance : Inhabited SymState where
  default := SymState.empty

/--
  Def. 2.3. `σ1.extends σ2` iff `σ1` extends `σ2`, i.e. `σ2 ⊆ σ1`.
-/
@[simp]
def SymState.extends (σ1 σ2 : SymState) : Bool :=
  σ2.all (fun x v => σ1.find? x == some v)

instance : BEq SymState where
  beq (σ1 σ2 : SymState) : Bool :=
    σ1.dom.all (λ x => x ∈ σ2.dom) ∧ σ2.dom.all (λ x => x ∈ σ1.dom) ∧ σ2.extends σ1

/--
  Def. 3.20, except that the values of the variables `xs` are also compared modulo the renaming.

  The paper requires equal values for `xs`. This is too strict for references: after `r = &x`, the
  borrow identifier in the value of `r` is arbitrary, and after `r = &y` for a local variable `y`, so is
  the name of the place. The variables `xs` themselves are not renamed.
-/
@[simp]
def SymState.eqModR (σ1 σ2 : SymState) (xs : List LVar) : Prop :=
  ∃ r : Renaming,
    r.bijective
    ∧ (∀ x ∈ xs, r.var x = x)
    ∧ (∀ x ∈ σ1.dom,
        r.var x ∈ σ2.dom ∧ σ1.find? x = renameOptVal (σ2.find? (r.var x)) r.inv)
    ∧ (∀ x ∈ σ2.dom,
        r.varInv x ∈ σ1.dom ∧ σ2.find? x = renameOptVal (σ1.find? (r.varInv x)) r)

instance : Repr SymState where
  reprPrec σ _ :=
    "["
    ++ σ.toList.foldl (fun r x => r ++ repr x.1 ++ "|->" ++ repr x.2 ++ ",") .nil
    ++ "]"
