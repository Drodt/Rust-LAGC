/-
  Work Package A2

  Based on section 2
-/

import Std
import ExtendedDeriveDecEq
import RustLAGC.Data.AssocList

open Std
open Lean

/--
  Def. 2.1. Type of variables in LAGC. Abbreviation of type String.
-/
abbrev LVar : Type := String

/--
  Def. 2.1. Type of places
-/
inductive Place where
  | pV : LVar → Place          -- Var
  | pN : Place → Nat → Place          -- Arrays
  | pI : Place → String → Place -- Structs
deriving instance BEq, DecidableEq, Repr for Place

/--
  Def. 2.1. Type of borrow identifiers
-/
inductive BId where
  | mk : LVar → BId
deriving instance BEq, DecidableEq, ReflBEq, LawfulBEq, Repr for BId

/-- Type of call identifiers -/
inductive CId where
  | mk : Nat → CId
deriving instance BEq, DecidableEq, ReflBEq, LawfulBEq for CId

instance : Repr CId where
  reprPrec i p :=
    match i with
    | ⟨n⟩ => reprPrec n p

mutual
  /--
    Def. 2.1. Type of starred values
  -/
  inductive Val where
    | b : Bool → Val       -- Mapping Lean types directly to SVal
    | z : Int → Val
    | refS : Place → BId → Val -- Shared reference
    | refM : Place → BId → Val -- Mutable reference
    | tuple : List Val → Val
    | arr : List Val → Val
-- ignore struct, enum, fn right now
end

derive_deceq Val

deriving instance Inhabited for Val

@[simp]
def Val.containsBId (v : Val) (b : BId) : Bool :=
  match v with
  | refS _ b' => b == b'
  | refM _ b' => b == b'
  | tuple vs => vs.attach.any fun ⟨v, _⟩ => v.containsBId b
  | arr vs => vs.attach.any fun ⟨v, _⟩ => v.containsBId b
  | _ => false

/-- The variable that a place belongs to. -/
@[simp]
def Place.root : Place → LVar
  | .pV x => x
  | .pN p _ | .pI p _ => p.root

/-- The variables that the references in a value refer to. -/
@[simp]
def Val.refVars (v : Val) : List LVar :=
  match v with
  | refS p _ | refM p _ => [p.root]
  | tuple vs | arr vs => vs.attach.flatMap fun ⟨v, _⟩ => v.refVars
  | b _ | z _ => []

/-- The value contains a reference, and hence a borrow identifier. -/
@[simp]
def Val.hasRef (v : Val) : Bool :=
  match v with
  | refS _ _ | refM _ _ => true
  | tuple vs | arr vs => vs.attach.any fun ⟨v, _⟩ => v.hasRef
  | b _ | z _ => false

/--
  Pretty-printer for values. Tuples are shown as `(v1, v2, v3)` and arrays as
  `[v1, v2, v3]`, each element printed with this same function.
-/
def Val.reprPrec : Val → Nat → Format
  | .b true, _ => "tt"
  | .b false, _ => "ff"
  | .z i, p => Repr.reprPrec i p
  | .refS pl bid, _ => "RefS(" ++ repr pl ++ ", " ++ repr bid ++ ")"
  | .refM pl bid, _ => "RefM(" ++ repr pl ++ ", " ++ repr bid ++ ")"
  | .tuple vs, _ =>
      Format.paren
        (Format.joinSep (vs.attach.map fun ⟨v, _⟩ => Val.reprPrec v 0)
          ("," ++ Format.line))
  | .arr vs, _ =>
      Format.bracket "["
        (Format.joinSep (vs.attach.map fun ⟨v, _⟩ => Val.reprPrec v 0)
          ("," ++ Format.line))
        "]"

instance : Repr Val where
  reprPrec := Val.reprPrec

-- Prints `(tt, 8, RefM(Place.pV "n", BId.mk "0"))`
#eval Val.tuple [Val.b true, Val.z 8, Val.refM (Place.pV "n") (BId.mk "0")]

-- Example 2.2
#check Val.tuple [Val.b True, Val.z 8, Val.refM (Place.pV "n") (BId.mk "0")]

-- Def. 2.1.
inductive SVal where
  | sym : SVal               -- Equivalent to *
  | val : Val -> SVal

deriving instance DecidableEq, Inhabited for SVal

@[simp]
def SVal.containsBId (sv : SVal) (b : BId) : Bool :=
  match sv with
  | .val v => v.containsBId b
  | _ => false

instance : Repr SVal where
  reprPrec sv _ :=
    match sv with
    | .sym => "*"
    | .val v => repr v

@[simp]
def SVal.asVal (sv : SVal) :=
  match sv with
  | .sym => none
  | .val v => some v

@[simp] def SVal.asVal! (sv : SVal) : Val := sv.asVal.get!

-- Def. 3.19, extended by a renaming of call identifiers
structure Renaming where
  var : LVar -> LVar
  varInv : LVar -> LVar
  borrow : BId -> BId
  borrowInv : BId → BId
  call : CId → CId
  callInv : CId → CId

namespace Renaming

@[simp]
def bijective (r : Renaming) : Prop :=
  (∀ (x y : LVar), r.var x = r.var y -> x = y)
  ∧ (∀ (y : LVar), ∃ (x : LVar), r.var x = y)
  ∧ (∀ (x y : BId), r.borrow x = r.borrow y -> x = y)
  ∧ (∀ (y : BId), ∃ (x : BId), r.borrow x = y)
  ∧ (∀ (x : LVar), r.varInv (r.var x) = x)
  ∧ (∀ x : BId, r.borrowInv (r.borrow x) = x)
  ∧ (∀ (x y : CId), r.call x = r.call y -> x = y)
  ∧ (∀ (y : CId), ∃ (x : CId), r.call x = y)
  ∧ (∀ x : CId, r.callInv (r.call x) = x)

@[simp]
def inv (r : Renaming) : Renaming :=
  .mk r.varInv r.var r.borrowInv r.borrow r.callInv r.call

@[simp]
def compose (r1 r2 : Renaming) : Renaming :=
  .mk (fun x => r2.var (r1.var x)) (fun x => r1.varInv (r2.varInv x))
    (fun x => r2.borrow (r1.borrow x)) (fun x => r1.borrowInv (r2.borrowInv x))
    (fun x => r2.call (r1.call x)) (fun x => r1.callInv (r2.callInv x))

/-- The renaming that changes nothing. -/
abbrev id : Renaming :=
  .mk (fun y => y) (fun y => y) (fun y => y) (fun y => y) (fun y => y) (fun y => y)

end Renaming

@[simp]
def Place.rename (p : Place) (κ : LVar -> LVar) : Place :=
  match p with
  | .pV x => .pV (κ x)
  | .pN p' n => .pN (p'.rename κ) n
  | .pI p' f => .pI (p'.rename κ) f

@[simp]
def Val.rename : Val -> Renaming -> Val
  | .tuple vs, r => .tuple (vs.map (fun v' => v'.rename r))
  | .arr vs, r => .arr (vs.map (fun v' => v'.rename r))
  -- | .struct s fs, r => .struct s (fs.map (fun f => ⟨ f.fst, f.snd.rename r ⟩))
  | .refS p bid, r => .refS (p.rename r.var) (r.borrow bid)
  | .refM p bid, r => .refM (p.rename r.var) (r.borrow bid)
  | v, _ => v

@[simp]
def SVal.rename : SVal → Renaming → SVal
  | .sym, _ => .sym
  | .val v, r => .val (v.rename r)

@[simp]
def renameOptVal : Option SVal → Renaming → Option SVal
  | .some sv, r => .some (sv.rename r)
  | .none, _ => .none
