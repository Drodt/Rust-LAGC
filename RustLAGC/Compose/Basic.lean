import Mathlib.Logic.Relation
import RustLAGC.Eval.Lemmas
import RustLAGC.Structures.State.Lemmas
import RustLAGC.Structures.Trace.Lemmas
import RustLAGC.Wf.Basic

/-!
  Sketch: trace composition (Sec. 3.3) and global semantics (Sec. 3.4).

  One deliberate deviation from the paper, explained where it occurs: `SymTrace.running` also stops after
  an invocation.

  The rule `Step.panic` is rule (53): after a panic it drops the variables of all open blocks, so that
  Lemma 3.23, (56), also holds for evaluations that panic.
-/

open SymTrace

/-! ### Concretization -/

namespace ConcrMap

def fillVal (ρ : ConcrMap) (x : LVar) : SVal → SVal
  | .sym =>
      match ρ.find? x with
      | some v => .val v
      | none => .sym
  | .val v => .val v

/--
  Replaces the symbolic values of `σ` by their values in `ρ`, without adding variables to `σ`.

  This is Def. 2.6. The older definition `applyOnState` adds all of `dom(ρ)` to *every* state. For
  `⟨σ⟩ ↷ compREv(i, X) ↷ σ[X ↦ *]` this puts `X` into the first state too, which then differs from
  `last(sh)`: the chop in rules (51) and (52) would never be defined.
-/
def fill (ρ : ConcrMap) (σ : SymState) : SymState :=
  ⟨σ.list.mapVal ρ.fillVal, σ.list.mapVal_preserves_noDups _ σ.noDups⟩

def fillElem (ρ : ConcrMap) : _root_.TraceElem → _root_.TraceElem
  | .state σ => .state (ρ.fill σ)
  | .event σ ev σ' => .event (ρ.fill σ) (ρ.applyOnEvent ev) (ρ.fill σ')

def fillTrace (ρ : ConcrMap) (τ : SymTrace) : SymTrace := τ.map ρ.fillElem

def empty : ConcrMap := ⟨.nil, by decide⟩

end ConcrMap

/-! ### Composition rules -/

/-- A configuration `sh, [k]`: the trace so far and the call stack (top first). -/
structure Config where
  sh : SymTrace
  k : List ContMarker

/-- The value returned by the last event, if that event is a return. -/
def SymTrace.returned? (sh : SymTrace) : Option Val :=
  match sh.events.getLast? with
  | some (.retEv v) => some v
  | _ => none

/--
  The top of the stack may continue: the last event is not a return, a panic or an invocation.

  For returns and panics, these are premises of rule (50). They are needed because `wf` allows further
  steps after `retEv` (so the code after a `return` could still run, and even return again) and silent
  steps after `panicEv`. The paper has no premise for `invEv`: there, the top of the stack waits for the
  result `?i` of the call, and by `wf` only rule (51) applies.
-/
def SymTrace.running (sh : SymTrace) : Bool :=
  match sh.events.getLast? with
  | some (.retEv _) | some .panicEv | some (.invEv ..) => false
  | _ => true

/--
  The premises shared by rules (50) to (52): some `τ · K(m) ∈ T` is concretized by `ρ`, and
  `sh ∗∗ ρ(τ) = sh'` is defined and well-formed.
-/
def Extend (sh : SymTrace) (T : Set ContTr) (sh' : SymTrace) (m : ContMarker) : Prop :=
  ∃ (τ : SymTrace) (ρ : ConcrMap),
    (τ, m) ∈ T ∧ ρ.isForTr τ ∧ chop sh (ρ.fillTrace τ) = some sh' ∧ wf sh'

/--
  The borrow identifier `b` occurs in the configuration, apart from its states: in an expression on the
  call stack, or in the value that the last event returns. Rules (14) and (15) must not pick it.
-/
def Config.containsBId (c : Config) (b : BId) : Bool :=
  c.k.any (·.expr.containsBId b) || c.sh.returned?.any (·.containsBId b)

/-- The variable `x` is in some state of the trace, possibly dropped later on. -/
def SymTrace.containsVar (sh : SymTrace) (x : LVar) : Bool := sh.states.any (x ∈ ·.dom)

/-- The names that are not fresh in the configuration; `Used` explains why. -/
def Config.used (c : Config) : Used := ⟨c.containsBId, c.sh.containsVar⟩

/-! #### Panics -/

/--
  The variables in the scopes of the open blocks of `e`: those in which the evaluation is currently
  taking place. All other blocks in `e` have not been evaluated yet, so their scopes are empty.
-/
def RExp.openScopes : RExp → List LVar
  | .v _ | .x _ | .get _ | .panic | .cont _ | .loop _ _ => []
  | .not e
  | .ret e
  | .brk _ e
  | .refS e
  | .refM e
  | .enumerate e _
  | .tplField e _
  | .ife e _ _
  | .mtch e _
  | .lframe _ _ e => e.openScopes
  | .op e1 _ e2 | .index e1 e2 | .assign e1 e2 => e1.openScopes ++ e2.openScopes
  | .tuple es | .arr es | .call _ es => es.attach.flatMap fun ⟨e, _⟩ => e.openScopes
  | .block [] e xs => xs ++ e.openScopes
  | .block (.expr e :: _) _ xs => xs ++ e.openScopes
  | .block (.decl _ e :: _) _ xs => xs ++ e.openScopes

/-- The variables in the scopes of all open blocks on the call stack. -/
def openScopes (k : List ContMarker) : List LVar := k.flatMap (·.expr.openScopes)

/-! #### All rules -/

inductive Step (P : RProg) : Config → Config → Prop where
  /--
    (50): evaluate the top of the stack. In the paper, a tuple or an array of values is a value itself. So
    `e` is normalized first; otherwise `[1, 2]` would be stuck once all its elements are values. The same
    holds for rule (52).
  -/
  | eval (hl : sh.last? = some σ) (hr : sh.running)
    (h : Extend sh (eval σ e.normalize (Config.used ⟨sh, ⟨e⟩ :: k⟩)) sh' m)
    : Step P ⟨sh, ⟨e⟩ :: k⟩ ⟨sh', m :: k⟩
  /-- (51): start a function. `wf` makes sure that it has just been invoked. -/
  | call (hl : sh.last? = some σ) (hf : foo ∈ P.main :: P.foo)
    (h : Extend sh (evalFn σ foo (Config.used ⟨sh, k⟩)) sh' m)
    : Step P ⟨sh, k⟩ ⟨sh', m :: k⟩
  /-- (52): the top has returned; drop it and let its caller read the value. -/
  | ret (hl : sh.last? = some σ) (hr : sh.returned? = some v)
    (h : Extend sh (eval σ e.normalize (Config.used ⟨sh, ⟨e⟩ :: k⟩)) sh' m)
    : Step P ⟨sh, top :: ⟨e⟩ :: k⟩ ⟨sh', m :: k⟩
  /--
    (53): after a panic, all open blocks are left at once: their variables are dropped, and `()` remains
    as the only expression. Without `hk`, the rule could be applied forever, as the panic stays the last
    event.
  -/
  | panic (hl : sh.last? = some σ) (hp : sh.events.getLast? = some .panicEv)
    (hk : k ≠ [⟨.unit⟩]) (hw : wf (sh ++ [.state (σ.removeAll (openScopes k))]))
    : Step P ⟨sh, k⟩ ⟨sh ++ [.state (σ.removeAll (openScopes k))], [⟨.unit⟩]⟩

/-! ### Global semantics -/

abbrev Steps (P : RProg) : Config → Config → Prop := Relation.ReflTransGen (Step P)

/-- Exactly `n` steps; for examples and for programs that do not terminate. -/
def StepN (P : RProg) : Nat → Config → Config → Prop
  | 0, c, d => c = d
  | n + 1, c, d => ∃ b, Step P c b ∧ StepN P n b d

def Final (P : RProg) (c : Config) : Prop := ∀ d, ¬Step P c d

def Config.init (σ : SymState) (e : RExp) : Config := ⟨singleton σ, [⟨e⟩]⟩

/-- Def. 3.13, finite traces: `sh ∈ Tr(e, σ)` for a maximal finite sequence of steps. -/
def Tr (P : RProg) (e : RExp) (σ : SymState) : Set SymTrace :=
  {sh | ∃ k, Steps P (.init σ e) ⟨sh, k⟩ ∧ Final P ⟨sh, k⟩}

/-- Def. 3.13, infinite case: an infinite run. Its trace is the limit of the `(r n).sh`. -/
def InfRun (P : RProg) (e : RExp) (σ : SymState) (r : Nat → Config) : Prop :=
  r 0 = .init σ e ∧ ∀ n, Step P (r n) (r (n + 1))

def RProg.Tr (P : RProg) : Set SymTrace :=
  _root_.Tr P (.call P.main.iden []) SymState.empty
