/-
  Work Package A2

  Based on section 3
-/

import RustLAGC.Structures.Value.Basic

/--
  Types of identifiers
-/
abbrev Label := String

/--
  Type of Rust variable names
-/
abbrev RVar := String

/--
  Enum of allowed operations in Rust
-/
inductive ROp where
  | add
  | sub
  | mul
-- Expand on demand
  deriving DecidableEq

instance : Repr ROp where
  reprPrec o _ := match o with
  | .add => "+"
  | .sub => "-"
  | .mul => "*"

mutual
/--
  Type of Rust statements
-/
inductive RExp where
  | v     : Val   → RExp
  | x     : RVar   → RExp
  | not   : RExp → RExp
  | op    : RExp → ROp → RExp → RExp
  -- | Block
  | ife   : RExp → RExp → RExp → RExp
  | loop  : Label → RExp → RExp
  | panic : RExp
  | tuple : List RExp → RExp
  | arr   : List RExp → RExp
  | refS : RExp → RExp
  | refM : RExp → RExp
  deriving Inhabited
end

derive_deceq RExp

/-- Binding strength of a binary operator, following Rust (`*` binds tighter than `+`, `-`). -/
def ROp.prec : ROp → Nat
  | .add => 65
  | .sub => 65
  | .mul => 70

open Std in
/--
  Pretty-printer for expressions in Rust-like syntax, e.g.
  `if !b { (x + 1, [tt, ff]) } else { panic!() }`.
  Values are printed with the `Repr Val` instance. Parentheses are only added where
  precedence requires them; `if`/`loop` are parenthesized when used as an operand.
-/
def RExp.reprPrec : RExp → Nat → Format
  | .v val, p => Repr.reprPrec val p
  | .x y, _ => Format.text y
  | .not e, _ => "!" ++ RExp.reprPrec e max_prec
  | .refS e, _ => "&" ++ RExp.reprPrec e max_prec
  | .refM e, _ => "&mut " ++ RExp.reprPrec e max_prec
  | .op e1 o e2, p =>
    -- binary operators are left-associative
    let f := RExp.reprPrec e1 o.prec ++ " " ++ repr o ++ " " ++ RExp.reprPrec e2 (o.prec + 1)
    if p > o.prec then Format.paren f else f
  | .ife c t e, p =>
    let f := "if " ++ RExp.reprPrec c 0 ++ " { " ++ RExp.reprPrec t 0 ++ " } else { "
      ++ RExp.reprPrec e 0 ++ " }"
    if p > 0 then Format.paren f else f
  | .loop lbl body, p =>
    let lbl' := if lbl.startsWith "'" then lbl else "'" ++ lbl
    let f := lbl' ++ ": loop { " ++ RExp.reprPrec body 0 ++ " }"
    if p > 0 then Format.paren f else f
  | .panic, _ => "panic!()"
  | .tuple es, _ =>
    Format.paren (Format.joinSep (es.attach.map fun ⟨e, _⟩ => RExp.reprPrec e 0) ("," ++ Format.line))
  | .arr es, _ =>
    Format.bracket "[" (Format.joinSep (es.attach.map fun ⟨e, _⟩ => RExp.reprPrec e 0) ("," ++ Format.line)) "]"

instance : Repr RExp where
  reprPrec := RExp.reprPrec

-- Prints `if !b { (x * (y + 1), [8, tt]) } else { 'l: loop { panic!() } }`
#eval RExp.ife (.not (.x "b"))
  (.tuple [.op (.x "x") .mul (.op (.x "y") .add (.v (.z 1))), .arr [.v (.z 8), .v (.b true)]])
  (.loop "l" .panic)

-- Prints `(&x, &mut (y + 1))`
#eval RExp.tuple [.refS (.x "x"), .refM (.op (.x "y") .add (.v (.z 1)))]

@[elab_as_elim, induction_eliminator]
def RExp.induction {motive : RExp -> Sort v}
  (v : ∀ val : Val, motive (RExp.v val))
  (pv : ∀ y : RVar, motive (RExp.x y))
  (not : ∀ e : RExp, motive e → motive (RExp.not e))
  (op : ∀ op' : ROp, ∀ e1 e2 : RExp, motive e1 → motive e2 → motive (RExp.op e1 op' e2))
  (ife : ∀ e1 e2 e3 : RExp, motive e1 → motive e2 → motive e3 → motive (RExp.ife e1 e2 e3))
  (loop : ∀ lbl : Label, ∀ e : RExp, motive e → motive (RExp.loop lbl e))
  (panic : motive RExp.panic)
  (tuple : ∀ vs : List RExp, (∀ v ∈ vs, motive v) → motive (RExp.tuple vs))
  (arr : ∀ vs : List RExp, (∀ v ∈ vs, motive v) → motive (RExp.arr vs))
  (refS : ∀ e : RExp, motive e → motive (RExp.refS e))
  (refM : ∀ e : RExp, motive e → motive (RExp.refM e))
  (e : RExp) : motive e := match e with
  | .v val => v val
  | .x y => pv y
  | .not e' => not e' (@induction motive v pv not op ife loop panic tuple arr refS refM e')
  | .refS e' => refS e' (@induction motive v pv not op ife loop panic tuple arr refS refM e')
  | .refM e' => refM e' (@induction motive v pv not op ife loop panic tuple arr refS refM e')
  | .op e1 o e2 =>
      op o e1 e2
        (@induction motive v pv not op ife loop panic tuple arr refS refM e1)
        (@induction motive v pv not op ife loop panic tuple arr refS refM e2)
  | .ife e1 e2 e3 =>
      ife e1 e2 e3
        (@induction motive v pv not op ife loop panic tuple arr refS refM e1)
        (@induction motive v pv not op ife loop panic tuple arr refS refM e2)
        (@induction motive v pv not op ife loop panic tuple arr refS refM e3)
  | .loop lbl e' =>
    loop lbl e'
      (@induction motive v pv not op ife loop panic tuple arr refS refM e')
  | .panic => panic
  | .tuple vs => tuple vs fun x _ => @induction motive v pv not op ife loop panic tuple arr refS refM x
  | .arr vs => arr vs fun x _ => @induction motive v pv not op ife loop panic tuple arr refS refM x

namespace RExp

def asValue (e : RExp) : Option Val := match e with
| .v val => some val
| _ => none

def isValue (e : RExp) : Bool := e.asValue.isSome

/--
  Normalizes tuple and array expressions: the elements are normalized first, and if all of them
  are then values, the expression becomes `RExp.v` of the corresponding tuple/array value.
  `es.attach` gives each recursive call the proof `e ∈ es`, which is what Lean needs to show
  `sizeOf e < sizeOf (.tuple es)`.
-/
def normalize (e : RExp) : RExp := match e with
| .tuple es =>
  let es' := es.attach.map (fun ⟨e, _⟩ => e.normalize)
  match es'.mapM asValue with
  | some vs => .v (.tuple vs)
  | none => .tuple es'
| .arr es =>
  let es' := es.attach.map (fun ⟨e, _⟩ => e.normalize)
  match es'.mapM asValue with
  | some vs => .v (.arr vs)
  | none => .arr es'
| .not e' => .not e'.normalize
| .op e1 o e2 => .op e1.normalize o e2.normalize
| .ife e1 e2 e3 => .ife e1.normalize e2.normalize e3.normalize
| .loop lbl body => .loop lbl body.normalize
| .panic => .panic
| e => e

@[simp] def isNormalized (e : RExp) : Bool := e.normalize = e

end RExp

/--
  Type of Rust statements
-/
inductive RStmt where
  | mk  : RExp → RStmt
  | lt  : RVar → Val → RStmt

/--
  Function definition in Rust

  Example:
    func "Hello World" [] RExp.v 2
-/
structure RFunc where
  func ::
  iden : Label
  par  : List RVar
  exp  : RExp

-- Program definition
structure RProg where
  prog ::
  foo  : List RFunc
  main : RFunc
