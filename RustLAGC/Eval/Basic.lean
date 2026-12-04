/-
  Work Package A3

  Based on section 3.1
-/

import Std
import Lean.Data.AssocList
import Mathlib.Data.Set.Image

import RustLAGC.Structures.Value.Basic
import RustLAGC.Structures.State.Basic
import RustLAGC.Structures.Trace.Basic
import RustLAGC.Structures.Rust.Basic

open Std
open Lean

open SVal
open SymTrace

open Val
open RStmt

abbrev ContTr := SymTrace × ContMarker

instance : Repr ContTr where
  reprPrec c _ := repr c.1 ++ " · " ++ repr c.2

/-- Applies `m` to the continuation marker of every continuation trace in `T`. -/
def replaceCont (T : Set ContTr) (m : RExp → RExp) : Set ContTr :=
  (fun (τ, ⟨e⟩) => (τ, ⟨ m e ⟩)) '' T

/--
  Splits a list of expressions at its first element that is not yet a value:
  `splitExprList es = (pre, some e, post)` means `es = pre ++ e :: post`, every element of `pre`
  is a value and `e` is not. If all elements are values, the result is `(es, none, [])`.
-/
def splitExprList (es : List RExp) (p : RExp → Bool) : (List RExp × (Option RExp) × List RExp) := match es with
| [] => ([], none, [])
| e :: es' =>
    if p e
      then (e :: (splitExprList es' p).1, (splitExprList es' p).2.1, (splitExprList es' p).2.2)
      else ([], some e, es')

/-- The expression picked by `splitExprList` is an element of the list. Used for termination of `eval`. -/
theorem splitExprList_mem {es pre post : List RExp} {e : RExp} {p : RExp → Bool}
    (h : splitExprList es p = (pre, some e, post)) : e ∈ es := by
  induction es generalizing pre with
  | nil => simp [splitExprList] at h
  | cons e' es' ih =>
    unfold splitExprList at h
    split at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, h2, h3⟩ := h
      exact List.mem_cons_of_mem _ (ih (pre := (splitExprList es' p).1) (Prod.ext rfl (Prod.ext h2 h3)))
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      simp [h.2.1]

/-- `splitExprList` really splits the list: `es = pre ++ e :: post`. -/
theorem splitExprList_eq {es pre post : List RExp} {e : RExp} {p : RExp → Bool}
    (h : splitExprList es p = (pre, some e, post)) : es = pre ++ e :: post := by
  induction es generalizing pre with
  | nil => simp [splitExprList] at h
  | cons e' es' ih =>
    unfold splitExprList at h
    split at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h2, h3⟩ := h
      exact congrArg (e' :: ·) (ih (pre := (splitExprList es' p).1) (Prod.ext rfl (Prod.ext h2 h3)))
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp

/-- If not every element satisfies `p`, `splitExprList` finds one that does not. -/
theorem splitExprList_some {es : List RExp} {p : RExp → Bool} (h : ¬ es.all p = true) :
    ∃ pre e post, splitExprList es p = (pre, some e, post) := by
  induction es with
  | nil => simp at h
  | cons e' es' ih =>
    unfold splitExprList
    by_cases he : p e' = true
    · simp only [List.all_cons, he, Bool.true_and] at h
      obtain ⟨pre, e, post, h'⟩ := ih h
      exact ⟨e' :: pre, e, post, by simp [he, h']⟩
    · exact ⟨[], e', es', by simp [he]⟩

abbrev HoleExp := RExp → RExp

def nextExp (e : RExp) (stop : RExp → Bool) : RExp × HoleExp := match e with
| .v vl => (.v vl, id)
| .x y => (.x y, id)
| .not e' =>
    if e'.isValue
      then (.not e', id)
      else
        let (e'', he) := nextExp e' RExp.isValue
        (e'', .not ∘ he)
| .ife e1 e2 e3 =>
    if e1.isValue
      then (.ife e1 e2 e3, id)
      else
        let (e', he) := nextExp e1 RExp.isValue
        (e', (.ife · e2 e3) ∘ he)
| .assign ae e =>
  if e.isValue ∧ ae.isAssignVal
    then (.assign ae e, id)
    else if ¬e.isValue
      then
        let (e', he) := nextExp e RExp.isValue
        (e', (.assign ae ·) ∘ he)
      else
        let (ae', he) := nextExp ae RExp.isAssignVal
        (ae', (.assign · e) ∘ he)
| .loop lbl body => (.loop lbl body, id)
| .panic => (.panic, id)
| .op e1 o e2 =>
  if e1.isValue ∧ e2.isValue
    then (.op e1 o e2, id)
    else if ¬e1.isValue
      then
        let (e', he) := nextExp e1 RExp.isValue
        (e', (.op · o e2) ∘ he)
      else
        let (e', he) := nextExp e2 RExp.isValue
        (e', (.op e1 o ·) ∘ he)
| .refS e1 =>
  if e1.isPlace
    then (.refS e1, id)
    else
      let (e', he) := nextExp e1 RExp.isPlace
      (e', .refS ∘ he)
| .refM e1 =>
  if e1.isPlace
    then (.refM e1, id)
    else
      let (e', he) := nextExp e1 RExp.isPlace
      (e', .refM ∘ he)
| .tuple es =>
  if es.all stop
    then (.tuple es, id)
    else match h : splitExprList es stop with
      | (es1, some e1, es2) =>
        have : e1 ∈ es := splitExprList_mem h
        let (e', he) := nextExp e1 stop
        (e', fun x => .tuple (es1 ++ [he x] ++ es2))
      | (_, none, _) => panic! "unreachable: some element does not satisfy `stop`"
| .arr es =>
  if es.all stop
    then (.arr es, id)
    else match h : splitExprList es stop with
      | (es1, some e1, es2) =>
        have : e1 ∈ es := splitExprList_mem h
        let (e', he) := nextExp e1 stop
        (e', fun x => .arr (es1 ++ [he x] ++ es2))
      | (_, none, _) => panic! "unreachable: some element does not satisfy `stop`"
termination_by e

theorem next_wf (e e' : RExp) (stop : RExp → Bool) (he : HoleExp) (res : nextExp e stop = (e', he)) :
  he e' = e := by
  induction e generalizing stop e' he with
  | v | pv | loop | panic =>
    simp [nextExp] at res
    rw [←res.right]
    simp [*]
  | not e1 ih =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · rcases h : nextExp e1 RExp.isValue with ⟨e'', he'⟩
      rw [h] at res
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
      simp [ih _ _ _ h]
  | ife e1 e2 e3 ih1 _ _ =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · rcases h : nextExp e1 RExp.isValue with ⟨e'', he'⟩
      rw [h] at res
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
      simp [ih1 _ _ _ h]
  | assign e1 e2 ih1 ih2 =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · split at res
      · rcases h : nextExp e2 RExp.isValue with ⟨e'', he'⟩
        rw [h] at res
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
        simp [ih2 _ _ _ h]
      · rcases h : nextExp e1 RExp.isAssignVal with ⟨e'', he'⟩
        rw [h] at res
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
        simp [ih1 _ _ _ h]
  | op o e1 e2 ih1 ih2 =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · split at res
      · rcases h : nextExp e1 RExp.isValue with ⟨e'', he'⟩
        rw [h] at res
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
        simp [ih1 _ _ _ h]
      · rcases h : nextExp e2 RExp.isValue with ⟨e'', he'⟩
        rw [h] at res
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
        simp [ih2 _ _ _ h]
  | refS e1 ih =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · rcases h : nextExp e1 RExp.isPlace with ⟨e'', he'⟩
      rw [h] at res
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
      simp [ih _ _ _ h]
  | refM e1 ih =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · rcases h : nextExp e1 RExp.isPlace with ⟨e'', he'⟩
      rw [h] at res
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
      simp [ih _ _ _ h]
  | tuple es ih =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · rename_i hall
      split at res
      · rename_i es1 e1 es2 hs
        rcases h : nextExp e1 stop with ⟨e'', he'⟩
        rw [h] at res
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
        simp [ih e1 (splitExprList_mem hs) _ _ _ h, splitExprList_eq hs]
      · rename_i hs
        obtain ⟨_, _, _, hs'⟩ := splitExprList_some hall
        simp [hs'] at hs
  | arr es ih =>
    unfold nextExp at res
    split at res
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj res; rfl
    · rename_i hall
      split at res
      · rename_i es1 e1 es2 hs
        rcases h : nextExp e1 stop with ⟨e'', he'⟩
        rw [h] at res
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
        simp [ih e1 (splitExprList_mem hs) _ _ _ h, splitExprList_eq hs]
      · rename_i hs
        obtain ⟨_, _, _, hs'⟩ := splitExprList_some hall
        simp [hs'] at hs

/-- If `nextExp` returns the identity hole, the selected expression is `e` itself. -/
theorem next_id (e e' : RExp) (stop : RExp → Bool) (res : nextExp e stop = (e', id)) : e' = e :=
  next_wf e e' stop id res

/--
  Local evaluation function. Returns the set of continuation traces for one evaluation step
  of `e` in state `σ`.
-/
-- TODO: Niklas Arbeiten bzgl. unendlicher Traces sichten
-- Contirnuation Marker bauen
def eval (σ : SymState) (e : RExp) : Set ContTr := match e with
  -- val
  | .v _   => ∅
  -- pv
  | .x y => {(singleton σ, ⟨ .v (σ.find! y).asVal! ⟩)}
  -- not
  | .not (.v (.b true)) => {(singleton σ, ⟨ .v (.b false) ⟩ )}
  | .not (.v (.b false)) => {(singleton σ, ⟨ .v (.b true) ⟩ )}
  | .not e' => replaceCont (eval σ e') .not
  -- ref s
  | .refS (.x y) => {(singleton σ, ⟨ .v (.refS (Place.pV y) ⟨ "fresh" ⟩) ⟩)}
  | .refS e' => replaceCont (eval σ e') .refS
  -- ref m
  | .refM (.x y) => {(singleton σ, ⟨ .v (.refM (Place.pV y) ⟨ "fresh" ⟩) ⟩)}
  | .refM e' => replaceCont (eval σ e') .refM
  -- addition
  | .op (.v (.z n1)) ROp.add (.v (.z n2)) =>
      if n1 + n2 ≤ 255
        then {(singleton σ, ⟨ .v (.z (n1 + n2)) ⟩ )}
        else {(singleton σ, ⟨ .panic ⟩ )}
  | .op (.v (.z _)) ROp.add (.v _) => panic! "cannot add number and other value"
  | .op (.v (.z n1)) ROp.add e2 => replaceCont (eval σ e2) (.op (.v (.z n1)) ROp.add ·)
  | .op (.v _) ROp.add _ => panic! "cannot only add numbers"
  | .op e1 ROp.add e2 => replaceCont (eval σ e1) (.op · ROp.add e2)
  -- subtraction
  | .op (.v (.z n1)) ROp.sub (.v (.z n2)) =>
      if n1 - n2 ≥ 0
        then {(singleton σ, ⟨ .v (.z (n1 - n2)) ⟩ )}
        else {(singleton σ, ⟨ .panic ⟩ )}
  | .op (.v (.z _)) ROp.sub (.v _) => panic! "cannot subtract number and other value"
  | .op (.v (.z n1)) ROp.sub e2 => replaceCont (eval σ e2) (.op (.v (.z n1)) ROp.sub ·)
  | .op (.v _) ROp.sub _ => panic! "cannot only subtract numbers"
  | .op e1 ROp.sub e2 => replaceCont (eval σ e1) (.op · ROp.sub e2)
  -- multiplication
  | .op (.v (.z n1)) ROp.mul (.v (.z n2)) =>
      if n1 * n2 ≤ 255
        then {(singleton σ, ⟨ .v (.z (n1 * n2)) ⟩ )}
        else {(singleton σ, ⟨ .panic ⟩ )}
  | .op (.v (.z _)) ROp.mul (.v _) => panic! "cannot multiply number and other value"
  | .op (.v (.z n1)) ROp.mul e2 => replaceCont (eval σ e2) (.op (.v (.z n1)) ROp.mul ·)
  | .op (.v _) ROp.mul _ => panic! "cannot only multiply numbers"
  | .op e1 ROp.mul e2 => replaceCont (eval σ e1) (.op · ROp.mul e2)
  -- if then else
  | .ife (.v (.b true)) e2 _ => {(singleton σ, ⟨ e2 ⟩ )}
  | .ife (.v (.b false)) _ e3 => {(singleton σ, ⟨ e3 ⟩ )}
  | .ife (.v _) _ _ => panic! "expected boolean condition"
  | .ife e1 e2 e3 => replaceCont (eval σ e1) (.ife · e2 e3)
  -- assignments
  | .assign (.x y) (.v vl) => {([TraceElem.state σ, TraceElem.state (σ.insert y (.val vl))], ⟨ .unit ⟩)}
  | .assign e1 (.v vl) => replaceCont (eval σ e1) (.assign · (.v vl))
  | .assign e1 e2 => replaceCont (eval σ e2) (.assign e1 ·)
  -- loop
  | .loop _ _ => panic! "loops to be supported"
  -- panic
  | .panic => {([.event σ EventMarker.panicEv σ], ⟨ .v (.tuple []) ⟩)}
  -- tuples and arrays: evaluate the leftmost element that is not yet a value
  | .tuple es => match h : splitExprList es RExp.isValue with
    | (pre, some e', post) =>
        have : e' ∈ es := splitExprList_mem h
        replaceCont (eval σ e') (fun x => .tuple (pre ++ [x] ++ post))
    | (_, none, _) => match es.mapM RExp.asValue with
      | some vs => {(singleton σ, ⟨ .v (.tuple vs) ⟩)}
      | none => panic! "unreachable: tuple element is neither a value nor evaluable"
  | .arr es => match h : splitExprList es RExp.isValue with
    | (pre, some e', post) =>
        have : e' ∈ es := splitExprList_mem h
        replaceCont (eval σ e') (fun x => .arr (pre ++ [x] ++ post))
    | (_, none, _) => match es.mapM RExp.asValue with
      | some vs => {(singleton σ, ⟨ .v (.arr vs) ⟩)}
      | none => panic! "unreachable: array element is neither a value nor evaluable"
termination_by e

/-! `eval` now returns a `Set`, which cannot be `#eval`ed. The examples from the paper are
  stated as equations instead, so they are checked when the file is built. -/

section Examples

/-- `replaceCont` maps a singleton set of continuation traces to a singleton. -/
@[simp] theorem replaceCont_singleton (c : ContTr) (m : RExp → RExp) :
    replaceCont {c} m = {(c.1, ⟨ m c.2.expr ⟩)} := by
  simp [replaceCont]

private abbrev σb : SymState := SymState.empty.insert "b" (SVal.val (.b false))

-- Example 3.2
example : eval σb (.x "b") = {(singleton σb, ⟨ .v (.b false) ⟩)} := by
  simp [eval]; rfl
example : eval σb (.not (.v (.b false))) = {(singleton σb, ⟨ .v (.b true) ⟩)} := by
  simp [eval]
example : eval σb (.not (.x "b")) = {(singleton σb, ⟨ .not (.v (.b false)) ⟩)} := by
  simp [eval]; rfl

-- Example 3.3
example : eval (SymState.empty.insert "arr" (SVal.val (.arr [.z 8, .z 8, .z 8]))) (.refM (.x "arr"))
    = {(singleton (SymState.empty.insert "arr" (SVal.val (.arr [.z 8, .z 8, .z 8]))),
        ⟨ .v (.refM (Place.pV "arr") ⟨ "fresh" ⟩) ⟩)} := by
  simp [eval]

-- Example 3.4
example : eval σb (.assign (.x "c") (.not (.x "b")))
    = {(singleton σb, ⟨ .assign (.x "c") (.not (.v (.b false))) ⟩)} := by
  simp [eval]; rfl
example : eval σb (.assign (.x "c") (.not (.v (.b false))))
    = {(singleton σb, ⟨ .assign (.x "c") (.v (.b true)) ⟩)} := by
  simp [eval]
example : eval σb (.assign (.x "c") (.v (.b true)))
    = {([TraceElem.state σb, TraceElem.state (σb.insert "c" (.val (.b true)))], ⟨ RExp.unit ⟩)} := by
  simp [eval]

end Examples
