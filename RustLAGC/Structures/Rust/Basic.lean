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
  | le
-- Expand on demand
deriving DecidableEq

instance : Repr ROp where
  reprPrec o _ :=
    match o with
    | .add => "+"
    | .sub => "-"
    | .mul => "*"
    | .le => "<="

inductive RPat where
  | wild : RPat
  | v : Val → RPat
  | pv : LVar → RPat
  -- | tuple : List RPat → RPat
  | or : RPat → RPat → RPat
deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def RPat.reprPrec (pat : RPat) (_ : Nat) : Std.Format :=
  match pat with
  | .wild => "_"
  | .v vl => repr vl
  | .pv x => repr x
  | .or p1 p2 => (reprPrec p1 0) ++ " | " ++ reprPrec p2 0

instance : Repr RPat where
  reprPrec := RPat.reprPrec

/-- The variables bound by a pattern. -/
@[simp]
def RPat.vars : RPat → List LVar
  | .wild | .v _ => []
  | .pv x => [x]
  | .or p1 p2 => p1.vars ++ p2.vars

/--
  Both sides of every alternative `p1 | p2` bind the same variables, as Rust requires. Then a pattern
  binds all of `vars` whenever it matches.
-/
@[simp]
def RPat.altsAgree : RPat → Bool
  | .wild | .v _ | .pv _ => true
  | .or p1 p2 =>
      p1.altsAgree
      && p2.altsAgree
      && p1.vars.all (· ∈ p2.vars)
      && p2.vars.all (· ∈ p1.vars)

@[simp]
def RPat.rename : RPat → LVar → LVar → RPat
  | .wild, _, _ => .wild
  | .v vl, _, _ => .v vl
  | .pv z, x, y => if z == x then .pv y else .pv z
  | .or p1 p2, x, y => .or (p1.rename x y) (p2.rename x y)

@[simp]
def RPat.renameAll (pat : RPat) (xs : List (LVar × LVar)) : RPat :=
  xs.foldl (fun p xy => p.rename xy.1 xy.2) pat

mutual
  inductive RStmt where
    | expr : RExp → RStmt
    | decl : RVar → RExp → RStmt

  structure RArm where
    pat : RPat
    body : RExp

  /--
    Type of Rust statements
  -/
  inductive RExp where
    | v : Val → RExp
    | x : RVar → RExp
    | not : RExp → RExp
    | op : RExp → ROp → RExp → RExp
    | assign : RExp → RExp → RExp
    | arr : List RExp → RExp
    | tuple : List RExp → RExp
    | call : String → List RExp → RExp
    -- method call, skipped as it's the same as a normal call
    | mtch : RExp → List RArm → RExp
    -- struct field access
    | tplField : RExp → Nat → RExp
    | index : RExp → RExp → RExp
    | refS : RExp → RExp
    | refM : RExp → RExp
    | brk : Label → RExp → RExp
    | cont : Label → RExp
    | ret : RExp → RExp
    -- struct
    | enumerate : RExp → Nat → RExp
    -- scoped block `{scope ≬ s e}` (Sec. 3.1.8): `scope` are the variables that the block has declared so
    -- far. It is empty in a source program, and grows when evaluation reaches a declaration.
    | block (s : List RStmt) (e : RExp) (scope : List RVar := []) : RExp
    | ife : RExp → RExp → RExp → RExp
    | loop : Label → RExp → RExp
    | panic : RExp
    -- loop frame: label, body of the loop (to restart it), expression currently evaluated
    | lframe : Label → RExp → RExp → RExp
    | get : CId → RExp
  deriving Inhabited
end

derive_deceq RExp

def RExp.unit : RExp := RExp.v (Val.tuple [])

/-- Binding strength of a binary operator, following Rust (`*` binds tighter than `+`, `-`). -/
def ROp.prec : ROp → Nat
  | .add => 65
  | .sub => 65
  | .mul => 70
  | .le => 60

open Std in

mutual

  def RStmt.reprPrec : RStmt → Nat → Format
    | .expr e, p => RExp.reprPrec e p
    | .decl x e, p => "let " ++ x ++ " = " ++ (RExp.reprPrec e p)

  /--
    Pretty-printer for expressions in Rust-like syntax, e.g.
    `if !b { (x + 1, [tt, ff]) } else { panic!() }`.
    Values are printed with the `Repr Val` instance. Parentheses are only added where
    precedence requires them; `if`, `loop` and assignments `lhs = rhs` are parenthesized when
    used as an operand.
  -/
  def RExp.reprPrec : RExp → Nat → Format
    | .v val, p => Repr.reprPrec val p
    | .x y, _ => Format.text y
    | .not e, _ => "!" ++ RExp.reprPrec e max_prec
    | .refS e, _ => "&" ++ RExp.reprPrec e max_prec
    | .refM e, _ => "&mut " ++ RExp.reprPrec e max_prec
    | .block s e xs, _ =>
        "{"
        ++ (if xs.isEmpty then "" else ", ".intercalate xs ++ " ≬ ")
        ++ (Format.joinSep (s.map (RStmt.reprPrec · 0)) (";" ++ Format.line))
        ++ RExp.reprPrec e max_prec
        ++ "}"
    | .op e1 o e2, p =>
        -- binary operators are left-associative
        let f :=
          RExp.reprPrec e1 o.prec ++ " " ++ repr o ++ " " ++ RExp.reprPrec e2 (o.prec + 1)
        if p > o.prec then Format.paren f else f
    | .ife c t e, p =>
        let f :=
          "if "
          ++ RExp.reprPrec c 0
          ++ " { "
          ++ RExp.reprPrec t 0
          ++ " } else { "
          ++ RExp.reprPrec e 0
          ++ " }"
        if p > 0 then Format.paren f else f
    | .loop lbl body, p =>
        let lbl' := if lbl.startsWith "'" then lbl else "'" ++ lbl
        let f := lbl' ++ ": loop { " ++ RExp.reprPrec body 0 ++ " }"
        if p > 0 then Format.paren f else f
    | .lframe lbl _ body, p =>
        let lbl' := if lbl.startsWith "'" then lbl else "'" ++ lbl
        let f := ": lframe(" ++ lbl' ++ ", " ++ RExp.reprPrec body 0 ++ ")"
        if p > 0 then Format.paren f else f
    | .assign lhs rhs, p =>
        -- assignment binds weakest, so it is parenthesized inside any other operator
        let f := RExp.reprPrec lhs 1 ++ " = " ++ RExp.reprPrec rhs 0
        if p > 0 then Format.paren f else f
    | .panic, _ => "panic!()"
    | .tuple es, _ =>
        Format.paren
          (Format.joinSep (es.attach.map fun ⟨e, _⟩ => RExp.reprPrec e 0)
            ("," ++ Format.line))
    | .arr es, _ =>
        Format.bracket "["
          (Format.joinSep (es.attach.map fun ⟨e, _⟩ => RExp.reprPrec e 0)
            ("," ++ Format.line))
          "]"
    | .call foo es, _ =>
        foo
        ++ "("
        ++ (Format.joinSep (es.attach.map fun ⟨e, _⟩ => RExp.reprPrec e 0)
              ("," ++ Format.line))
        ++ ")"
    | .index e1 e2, _ => (RExp.reprPrec e1 0) ++ "[" ++ RExp.reprPrec e2 0 ++ "]"
    | .enumerate e n, _ => "[" ++ RExp.reprPrec e 0 ++ "; " ++ repr n ++ "]"
    | .get i, _ => "?" ++ repr i
    | .ret e, _ => "return " ++ RExp.reprPrec e 0
    | .brk lbl e, _ =>
        let lbl' := if lbl.startsWith "'" then lbl else "'" ++ lbl
        "break " ++ lbl' ++ RExp.reprPrec e 0
    | .cont lbl, _ =>
        let lbl' := if lbl.startsWith "'" then lbl else "'" ++ lbl
        "continue " ++ lbl'
    | .tplField e n, p => (RExp.reprPrec e p) ++ "." ++ repr n
    | .mtch e arms, _ =>
        "match "
        ++ (RExp.reprPrec e 0)
        ++ " "
        ++ Format.bracket "{"
            (Format.joinSep (arms.map (RArm.reprPrec · 0)) ("," ++ Format.line)) "}"

  -- Match on the structure instead of using projections, so that `body` is visibly a subterm
  -- for structural recursion.
  def RArm.reprPrec : RArm → Nat → Format
    | ⟨pat, body⟩, _ => (repr pat) ++ " => " ++ (RExp.reprPrec body 0)

end

instance : Repr RExp where
  reprPrec := RExp.reprPrec

-- Prints `if !b { (x * (y + 1), [8, tt]) } else { 'l: loop { panic!() } }`
#eval
  RExp.ife (.not (.x "b"))
    (.tuple [
      .op (.x "x") .mul (.op (.x "y") .add (.v (.z 1))),
      .arr [.v (.z 8), .v (.b true)]
    ])
    (.loop "l" .panic)

-- Prints `(&x, &mut (y + 1))`
#eval RExp.tuple [.refS (.x "x"), .refM (.op (.x "y") .add (.v (.z 1)))]

-- Prints `if b { x = x * 2 } else { !(y = tt) }`
#eval
  RExp.ife (.x "b") (.assign (.x "x") (.op (.x "x") .mul (.v (.z 2))))
    (.not (.assign (.x "y") (.v (.b true))))

@[elab_as_elim, induction_eliminator]
def RExp.induction {motive : RExp -> Sort v}
    (v : ∀ val : Val, motive (RExp.v val))
    (pv : ∀ y : RVar, motive (RExp.x y))
    (not : ∀ e : RExp, motive e → motive (RExp.not e))
    (block
      : ∀ s : List RStmt,
        ∀ e : RExp, ∀ scope : List RVar, motive e → motive (RExp.block s e scope))
    (op : ∀ op' : ROp, ∀ e1 e2 : RExp, motive e1 → motive e2 → motive (RExp.op e1 op' e2))
    (ife
      : ∀ e1 e2 e3 : RExp, motive e1 → motive e2 → motive e3 → motive (RExp.ife e1 e2 e3))
    (loop : ∀ lbl : Label, ∀ e : RExp, motive e → motive (RExp.loop lbl e))
    (lframe
      : ∀ lbl : Label,
        ∀ body e : RExp, motive body → motive e → motive (RExp.lframe lbl body e))
    (panic : motive RExp.panic)
    (tuple : ∀ vs : List RExp, (∀ v ∈ vs, motive v) → motive (RExp.tuple vs))
    (arr : ∀ vs : List RExp, (∀ v ∈ vs, motive v) → motive (RExp.arr vs))
    (call
      : ∀ foo : String,
        ∀ es : List RExp, (∀ e ∈ es, motive e) → motive (RExp.call foo es))
    (refS : ∀ e : RExp, motive e → motive (RExp.refS e))
    (refM : ∀ e : RExp, motive e → motive (RExp.refM e))
    (assign : ∀ e1 e2 : RExp, motive e1 → motive e2 → motive (RExp.assign e1 e2))
    (index : ∀ e1 e2 : RExp, motive e1 → motive e2 → motive (RExp.index e1 e2))
    (enumerate : ∀ n : Nat, ∀ e : RExp, motive e → motive (RExp.enumerate e n))
    (get : ∀ i : CId, motive (RExp.get i))
    (ret : ∀ e : RExp, motive e → motive (RExp.ret e))
    (brk : ∀ lbl : Label, ∀ e : RExp, motive e → motive (RExp.brk lbl e))
    (cont : ∀ lbl : Label, motive (RExp.cont lbl))
    (tplField : ∀ e : RExp, ∀ n : Nat, motive e → motive (RExp.tplField e n))
    (mtch : ∀ e : RExp, ∀ arms : List RArm, motive e → motive (RExp.mtch e arms))
    (e : RExp)
    : motive e :=
  match e with
  | .v val => v val
  | .x y => pv y
  | .not e' =>
      not e'
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e')
  | .block s e' xs =>
      block s e' xs
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e')
  | .refS e' =>
      refS e'
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e')
  | .refM e' =>
      refM e'
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e')
  | .op e1 o e2 =>
      op o e1 e2
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e1)
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e2)
  | .ife e1 e2 e3 =>
      ife e1 e2 e3
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e1)
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e2)
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e3)
  | .loop lbl e' =>
      loop lbl e'
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e')
  | .lframe lbl body e' =>
      lframe lbl body e'
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch body)
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e')
  | .panic => panic
  | .tuple vs =>
      tuple vs
        fun x _ =>
          @induction motive v pv not block op ife loop lframe panic tuple arr call refS
            refM assign index enumerate get ret brk cont tplField mtch x
  | .arr vs =>
      arr vs
        fun x _ =>
          @induction motive v pv not block op ife loop lframe panic tuple arr call refS
            refM assign index enumerate get ret brk cont tplField mtch x
  | .call foo es =>
      call foo es
        fun x _ =>
          @induction motive v pv not block op ife loop lframe panic tuple arr call refS
            refM assign index enumerate get ret brk cont tplField mtch x
  | .assign e1 e2 =>
      assign e1 e2
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e1)
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e2)
  | .index e1 e2 =>
      index e1 e2
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e1)
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e2)
  | .enumerate e1 n =>
      enumerate n e1
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e1)
  | .get i => get i
  | .ret e =>
      ret e
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e)
  | .brk lbl e =>
      brk lbl e
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e)
  | .cont lbl => cont lbl
  | .tplField e' n =>
      tplField e' n
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e')
  | .mtch e' arms =>
      mtch e' arms
        (@induction motive v pv not block op ife loop lframe panic tuple arr call refS
          refM assign index enumerate get ret brk cont tplField mtch e')

namespace RExp

@[simp]
def asValue (e : RExp) : Option Val :=
  match e with
  | .v val => some val
  | _ => none

@[simp] def isValue (e : RExp) : Bool := e.asValue.isSome

@[simp]
def isPlaceExp (e : RExp) : Bool :=
  match e with
  | .x _ => true
  | _ => false

@[simp]
def isPlace (e : RExp) : Bool :=
  match e with
  | .x _ => true
  | _ => false

/--
  Expressions that may appear on the left of an assignment: places, and tuples/arrays of them.
  `es.attach` gives each recursive call the proof `e ∈ es`, which Lean needs for termination.
-/
@[simp]
def isAssignExp (e : RExp) : Bool :=
  e.isPlaceExp
  || match e with
      | .tuple es => es.attach.all fun ⟨e', _⟩ => isAssignExp e'
      | .arr es => es.attach.all fun ⟨e', _⟩ => isAssignExp e'
      | _ => false

@[simp]
def isAssignVal (e : RExp) : Bool :=
  e.isPlace
  || match e with
      | .tuple es => es.attach.all fun ⟨e', _⟩ => isAssignVal e'
      | .arr es => es.attach.all fun ⟨e', _⟩ => isAssignVal e'
      | _ => false

@[simp]
def isBreakValOrContinue : RExp → Bool
  | .cont _ => true
  | .brk _ e => e.isValue
  | _ => false

/--
  Expressions that leave the block around them: `break`, `return`, `continue`, and a panic.

  This is only used for the expression that `nextExp` finds. It is not checked that the argument of a
  `break` or `return` is a value, because `nextExp` guarantees it (see `nextExp_jump_isValue`): otherwise
  it finds an expression in the argument instead.
-/
@[simp]
def leavesBlock : RExp → Bool
  | .cont _ | .panic | .brk _ _ | .ret _ => true
  | _ => false

/-- The expression that is evaluated first in the block `{ s e }`. -/
@[simp]
def blockHead : List RStmt → RExp → RExp
  | [], e => e
  | .decl _ e' :: _, _ | .expr e' :: _, _ => e'

end RExp

mutual
  def RStmt.normalize : RStmt → RStmt
    | .expr e => .expr e.normalize
    | .decl x e => .decl x e.normalize

  /--
    Normalizes tuple and array expressions: the elements are normalized first, and if all of them
    are then values, the expression becomes `RExp.v` of the corresponding tuple/array value.
    `es.attach` gives each recursive call the proof `e ∈ es`, which is what Lean needs to show
    `sizeOf e < sizeOf (.tuple es)`.
  -/
  def RExp.normalize (e : RExp) : RExp :=
    match e with
    | .tuple es =>
        let es' := es.attach.map (fun ⟨e, _⟩ => e.normalize)
        match es'.mapM RExp.asValue with
        | some vs => .v (.tuple vs)
        | none => .tuple es'
    | .arr es =>
        let es' := es.attach.map (fun ⟨e, _⟩ => e.normalize)
        match es'.mapM RExp.asValue with
        | some vs => .v (.arr vs)
        | none => .arr es'
    | .not e' => .not e'.normalize
    | .op e1 o e2 => .op e1.normalize o e2.normalize
    | .ife e1 e2 e3 => .ife e1.normalize e2.normalize e3.normalize
    | .loop lbl body => .loop lbl body.normalize
    | .lframe lbl body e => .lframe lbl body.normalize e.normalize
    | .refS e' => .refS e'.normalize
    | .refM e' => .refM e'.normalize
    | .assign e1 e2 => .assign e1.normalize e2.normalize
    | .panic => .panic
    | .block s e xs => .block (s.map RStmt.normalize) e.normalize xs
    | .index e1 e2 => .index e1.normalize e2.normalize
    | .enumerate e1 n => .enumerate e1.normalize n
    | .call foo es =>
        let es' := es.attach.map (fun ⟨e, _⟩ => e.normalize)
        .call foo es'
    | .ret e' => .ret e'.normalize
    | .brk lbl e' => .brk lbl e'.normalize
    | .tplField e' n => .tplField e'.normalize n
    | .mtch e arms => .mtch e.normalize arms
    | e => e
end

@[simp] def RExp.isNormalized (e : RExp) : Bool := e.normalize = e

mutual
  /-- If the pattern binds `x`, then `x` in the body is the variable of the pattern and stays. -/
  def RArm.rename : RArm → RVar → RVar → RArm
    | ⟨pat, body⟩, x, y => if x ∈ pat.vars then ⟨pat, body⟩ else ⟨pat, body.rename x y⟩

  def RStmt.rename : RStmt → RVar → RVar → RStmt
    | .decl x e, y, z => if x == y then .decl z (e.rename y z) else .decl x (e.rename y z)
    | .expr e, y, z => .expr (e.rename y z)

  def RExp.rename : RExp → RVar → RVar → RExp
    | .v vl,_,_ => .v vl
    | .x pv, x, y => if pv == x then .x y else .x pv
    | .not e1, x, y => .not (RExp.rename e1 x y)
    | .op e1 o e2, x, y => .op (e1.rename x y) o (e2.rename x y)
    | .ife e1 e2 e3, x, y => .ife (e1.rename x y) (e2.rename x y) (e3.rename x y)
    | .loop lbl body, x, y => .loop lbl (body.rename x y)
    | .lframe lbl body e, x, y => .lframe lbl (body.rename x y) (e.rename x y)
    | .refS e1, x, y => .refS (e1.rename x y)
    | .refM e1, x, y => .refM (e1.rename x y)
    | .assign e1 e2, x, y => .assign (e1.rename x y) (e2.rename x y)
    | .panic,_,_ => .panic
    | .tuple es, x, y =>
        let es' := es.attach.map (fun ⟨e, _⟩ => e.rename x y)
        .tuple es'
    | .arr es, x, y =>
        let es' := es.attach.map (fun ⟨e, _⟩ => e.rename x y)
        .arr es'
    | .block s e2 xs, x, y =>
        .block (s.map (RStmt.rename · x y)) (e2.rename x y)
          (xs.map (fun z => if z = x then y else z))
    | .index e1 e2, x, y => .index (e1.rename x y) (e2.rename x y)
    | .enumerate e' n, x, y => .enumerate (e'.rename x y) n
    | .call foo es, x, y => .call foo (es.attach.map (fun ⟨e, _⟩ => e.rename x y))
    | .get i,_,_ => .get i
    | .ret e1, x, y => .ret (e1.rename x y)
    | .brk lbl e, x, y => .brk lbl (e.rename x y)
    | .cont lbl,_,_ => .cont lbl
    | .tplField e n, x, y => .tplField (e.rename x y) n
    | .mtch e arms, x, y => .mtch (e.rename x y) (arms.map (RArm.rename · x y))
end

@[simp]
def RExp.renameAll (e : RExp) (xs : List (LVar × LVar)) : RExp :=
  xs.foldl (fun e' xy => e'.rename xy.1 xy.2) e

@[simp]
def RStmt.exprs : RStmt → List RExp
  | .decl _ e => [e]
  | .expr e => [e]

mutual
  @[simp]
  def RArm.wf : RArm → Bool
    | ⟨_, body⟩ => body.wf

  /-- A statement is well-formed if its expression is. -/
  @[simp]
  def RStmt.wf : RStmt → Bool
    | .decl _ e => e.wf
    | .expr e => e.wf

  /--
    Well-formedness of expressions: assignments only assign to assignable expressions,
    references are only taken of places, and all subexpressions are well-formed.
  -/
  @[simp]
  def RExp.wf : RExp → Bool
    | .v _ => true
    | .x _ => true
    | .not e1 => e1.wf
    | .op e1 _ e2 => e1.wf ∧ e2.wf
    | .ife e1 e2 e3 => e1.wf ∧ e2.wf ∧ e3.wf
    | .assign e1 e2 => e1.isAssignExp ∧ e1.wf ∧ e2.wf
    | .arr es => es.attach.all (fun ⟨e, _⟩ => e.wf)
    | .tuple es => es.attach.all (fun ⟨e, _⟩ => e.wf)
    | .refS e => e.isPlaceExp ∧ e.wf
    | .refM e => e.isPlaceExp ∧ e.wf
    | .panic => true
    | .loop _ e => e.wf
    | .lframe _ body e => body.wf ∧ e.wf
    | .block s e _ => s.attach.all (fun ⟨st, _⟩ => st.wf) ∧ e.wf
    | .index e1 e2 => e1.wf ∧ e2.wf
    | .enumerate e' _ => e'.wf
    | .call _ es => es.attach.all (fun ⟨e, _⟩ => e.wf)
    | .get _ => true
    | .ret e => e.wf
    | .brk _ e => e.wf
    | .cont _ => true
    | .tplField e _ => e.wf
    | .mtch e arms => e.wf ∧ arms.attach.all (fun ⟨a, _⟩ => a.wf)
end

/--
  All variables that occur in the expression are bound before use: by a parameter or a variable of the
  state (`bs`), by an earlier declaration of an enclosing block, or by the pattern of an enclosing arm.
-/
def RExp.varsBound (e : RExp) (bs : List RVar) : Bool :=
  match e with
  | .v _ | .get _ | .panic | .cont _ => true
  | .x y => y ∈ bs
  | .not e
  | .refS e
  | .refM e
  | .ret e
  | .loop _ e
  | .brk _ e
  | .enumerate e _
  | .tplField e _ => e.varsBound bs
  | .op e1 _ e2 | .assign e1 e2 | .index e1 e2 | .lframe _ e1 e2 =>
      e1.varsBound bs && e2.varsBound bs
  | .ife e1 e2 e3 => e1.varsBound bs && e2.varsBound bs && e3.varsBound bs
  | .arr es | .tuple es | .call _ es => es.attach.all (fun ⟨e, _⟩ => e.varsBound bs)
  | .block [] e _ => e.varsBound bs
  -- `y` is not bound in its own initial value
  | .block (.decl y e1 :: s) e _ =>
      e1.varsBound bs && (RExp.block s e).varsBound (y :: bs)
  | .block (.expr e1 :: s) e _ => e1.varsBound bs && (RExp.block s e).varsBound bs
  | .mtch e arms =>
      e.varsBound bs
      && arms.attach.all
          (fun ⟨⟨pat, body⟩, _⟩ =>
            pat.altsAgree && body.varsBound (pat.vars ++ bs))
termination_by e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; (try simp at this); omega)

/-- No literal in the pattern contains a reference. -/
@[simp]
def RPat.isSource : RPat → Bool
  | .wild | .pv _ => true
  | .v vl => !vl.hasRef
  | .or p1 p2 => p1.isSource && p2.isSource

/--
  The expression can be written in a source program: it contains no reference values, neither in
  expressions nor in patterns, and no `?i`. Evaluation introduces both with arbitrary identifiers, so a
  fixed one could tell apart runs that only differ in this choice. Its blocks have not declared any
  variables yet.

  This is not a part of `RExp.wf`, because it does not hold during evaluation: `&x` evaluates to a
  reference value, and a call to `?i`.
-/
def RExp.isSource (e : RExp) : Bool :=
  match e with
  | .v vl => !vl.hasRef
  | .get _ => false
  | .x _ | .panic | .cont _ => true
  | .not e
  | .refS e
  | .refM e
  | .ret e
  | .loop _ e
  | .brk _ e
  | .enumerate e _
  | .tplField e _ => e.isSource
  | .op e1 _ e2 | .assign e1 e2 | .index e1 e2 | .lframe _ e1 e2 =>
      e1.isSource && e2.isSource
  | .ife e1 e2 e3 => e1.isSource && e2.isSource && e3.isSource
  | .arr es | .tuple es | .call _ es => es.attach.all (fun ⟨e, _⟩ => e.isSource)
  | .block [] e xs => xs.isEmpty && e.isSource
  | .block (.decl _ e1 :: s) e xs | .block (.expr e1 :: s) e xs =>
      xs.isEmpty && e1.isSource && (RExp.block s e).isSource
  | .mtch e arms =>
      e.isSource
      && arms.attach.all (fun ⟨⟨pat, body⟩, _⟩ => pat.isSource && body.isSource)
termination_by e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; (try simp at this); omega)

/-- The borrow identifier `b` occurs in a literal of the pattern. -/
@[simp]
def RPat.containsBId : RPat → BId → Bool
  | .wild, _ | .pv _, _ => false
  | .v vl, b => vl.containsBId b
  | .or p1 p2, b => p1.containsBId b || p2.containsBId b

/-- The borrow identifier `b` occurs in the expression, i.e. in one of its values. -/
def RExp.containsBId (e : RExp) (b : BId) : Bool :=
  match e with
  | .v vl => vl.containsBId b
  | .get _ | .x _ | .panic | .cont _ => false
  | .not e
  | .refS e
  | .refM e
  | .ret e
  | .loop _ e
  | .brk _ e
  | .enumerate e _
  | .tplField e _ => e.containsBId b
  | .op e1 _ e2 | .assign e1 e2 | .index e1 e2 | .lframe _ e1 e2 =>
      e1.containsBId b || e2.containsBId b
  | .ife e1 e2 e3 => e1.containsBId b || e2.containsBId b || e3.containsBId b
  | .arr es | .tuple es | .call _ es => es.attach.any (fun ⟨e, _⟩ => e.containsBId b)
  | .block [] e _ => e.containsBId b
  | .block (.decl _ e1 :: s) e _ | .block (.expr e1 :: s) e _ =>
      e1.containsBId b || (RExp.block s e).containsBId b
  | .mtch e arms =>
      e.containsBId b
      || arms.attach.any (fun ⟨⟨pat, body⟩, _⟩ => pat.containsBId b || body.containsBId b)
termination_by e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; (try simp at this); omega)

/--
  Function definition in Rust

  Example:
    func "Hello World" [] RExp.v 2
-/
structure RFunc where
  func ::
  iden : String
  par : List RVar
  exp : RExp

-- Program definition
structure RProg where
  prog ::
  foo : List RFunc
  main : RFunc

mutual
  @[simp]
  def RArm.getLoops : RArm → List RExp
    | ⟨_, body⟩ => body.getLoops

  @[simp]
  def RStmt.getLoops : RStmt → List RExp
    | .decl _ e => e.getLoops
    | .expr e => e.getLoops

  @[simp]
  def RExp.getLoops : RExp → List RExp
    | .v _ => []
    | .x _ => []
    | .get _ => []
    | .not e => e.getLoops
    | .op e1 _ e2 => e1.getLoops ++ e2.getLoops
    | .ife e1 e2 e3 => e1.getLoops ++ e2.getLoops ++ e3.getLoops
    | .block s e _ => s.attach.flatMap (fun ⟨x,_⟩ => x.getLoops) ++ e.getLoops
    | .refS e => e.getLoops
    | .refM e => e.getLoops
    | .panic => []
    | .index e1 e2 => e1.getLoops ++ e2.getLoops
    | .enumerate e _ => e.getLoops
    | .tuple es => es.attach.flatMap (fun ⟨x,_⟩ => x.getLoops)
    | .arr es => es.attach.flatMap (fun ⟨x,_⟩ => x.getLoops)
    | .assign e1 e2 => e1.getLoops ++ e2.getLoops
    | .loop lbl e => [.loop lbl e] ++ e.getLoops
    | .lframe _ _ e => e.getLoops
    | .call _ es => es.attach.flatMap (fun ⟨x,_⟩ => x.getLoops)
    | .ret e => e.getLoops
    | .brk _ e => e.getLoops
    | .cont _ => []
    | .tplField e _ => e.getLoops
    | .mtch e arms => e.getLoops ++ arms.flatMap RArm.getLoops
end

mutual
  @[simp]
  def RArm.declVars : RArm → List RVar
    | ⟨pat, body⟩ => pat.vars ++ body.declVars

  @[simp]
  def RStmt.declVars : RStmt → List RVar
    | .decl x e => x :: e.declVars
    | .expr e => e.declVars

  def RExp.declVars : RExp → List RVar
    | .v _ | .x _ | .get _ | .panic | .cont _ => []
    | .not e => e.declVars
    | .op e1 _ e2 => e1.declVars ++ e2.declVars
    | .ife e1 e2 e3 => e1.declVars ++ e2.declVars ++ e3.declVars
    | .block s e _ => s.attach.flatMap (fun ⟨x,_⟩ => x.declVars) ++ e.declVars
    | .refS e => e.declVars
    | .refM e => e.declVars
    | .index e1 e2 => e1.declVars ++ e2.declVars
    | .enumerate e _ => e.declVars
    | .tuple es => es.attach.flatMap (fun ⟨x,_⟩ => x.declVars)
    | .arr es => es.attach.flatMap (fun ⟨x,_⟩ => x.declVars)
    | .assign e1 e2 => e1.declVars ++ e2.declVars
    | .loop _ e => e.declVars
    | .lframe _ body e => body.declVars ++ e.declVars
    | .call _ es => es.attach.flatMap (fun ⟨x,_⟩ => x.declVars)
    | .ret e => e.declVars
    | .brk _ e => e.declVars
    | .tplField e _ => e.declVars
    | .mtch e arms => e.declVars ++ arms.flatMap RArm.declVars
end

@[simp]
def getLoopFromList (es : List RExp) (lbl : Label) : Option RExp :=
  es.find?
    (fun x =>
      match x with
      | .loop lbl' _ => lbl == lbl'
      | _ => false)

@[simp]
def getLabels (es : List RExp) : List Label :=
  es.filterMap
    (fun x =>
      match x with
      | .loop lbl _ => some lbl
      | _ => none)

@[simp]
def List.noDups {α} [BEq α] : List α → Bool
  | [] => true
  | h :: t => ¬t.contains h ∧ t.noDups

@[simp] def RFunc.getLoops (foo : RFunc) : List RExp := foo.exp.getLoops

@[simp]
def RProg.getLoops (P : RProg) : List RExp :=
  P.foo.attach.flatMap (fun ⟨x,_⟩ => x.getLoops) ++ P.main.getLoops

@[simp]
def RProg.getLoop (P : RProg) (lbl : Label) : Option RExp :=
  getLoopFromList P.getLoops lbl

@[simp]
def RProg.lookup (P : RProg) (name : String) : Option RFunc :=
  P.foo.find? (fun x => x.iden == name)

@[simp]
def RProg.declVars (P : RProg) : List RVar :=
  P.foo.attach.flatMap (fun ⟨x,_⟩ => x.exp.declVars) ++ P.main.exp.declVars

@[simp]
def RProg.wf (P : RProg) : Prop :=
  -- TODO: expand
  (getLabels P.getLoops).noDups
  ∧ ((P.main :: P.foo).map RFunc.iden).noDups
  ∧ P.foo.all (fun foo => foo.exp.wf)
  ∧ P.main.exp.wf
  -- all variables are bound before use
  ∧ (P.main :: P.foo).all (fun foo => foo.exp.varsBound foo.par)
  -- no reference values and no `?i`
  ∧ (P.main :: P.foo).all (fun foo => foo.exp.isSource)

section Examples

-- `{ let x = true; x }` and `{ let x = y; x }`
example : (RExp.block [.decl "x" (.v (.b true))] (.x "x")).varsBound [] := by
  simp [RExp.varsBound]

example : ¬ (RExp.block [.decl "x" (.x "y")] (.x "x")).varsBound [] := by
  simp [RExp.varsBound]

-- `{ { let x = true; x }; x }`: the scope of `x` ends with the inner block
example
    : ¬ (RExp.block [.expr (.block [.decl "x" (.v (.b true))] (.x "x"))]
          (.x "x")).varsBound
          [] := by
  simp [RExp.varsBound]

-- `match 5 { y => y + n }` for a parameter `n`, and `match 5 { y | _ => y }`
example
    : (RExp.mtch (.v (.z 5)) [⟨.pv "y", .op (.x "y") .add (.x "n")⟩]).varsBound
        ["n"] := by
  simp [RExp.varsBound]

example : ¬ (RExp.mtch (.v (.z 5)) [⟨.or (.pv "y") .wild, .x "y"⟩]).varsBound [] := by
  simp [RExp.varsBound]

-- `match 6 { 6 | x => x }`: the arm would have its own `x`, which has no value if `6` matches
example
    : ¬ (RExp.mtch (.v (.z 6)) [⟨.or (.v (.z 6)) (.pv "x"), .x "x"⟩]).varsBound
          ["x"] := by
  simp [RExp.varsBound]

-- `match &x { &x => 1 }` where the pattern fixes the borrow identifier, and `(&x, 1)`
example
    : ¬ (RExp.mtch (.refS (.x "x"))
          [⟨.v (.refS (.pV "x") ⟨"0"⟩), .v (.z 1)⟩]).isSource := by
  simp [RExp.isSource]

example : (RExp.tuple [.refS (.x "x"), .v (.z 1)]).isSource := by
  simp [RExp.isSource]

end Examples
