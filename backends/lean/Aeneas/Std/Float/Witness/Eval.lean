module
public import Aeneas.Std.Float.Rust
public import Lean.ToExpr
public meta import Lean
@[expose] public section

/-!
# `float_eval`: closed float terms, evaluated by the compiler and checked by the kernel (DESIGN.md §7.6)

A witness about extracted float code splits into a monadic skeleton (handled by `step`) and
*closed* float leaves such as `FScalar.add (FScalar.lit .F64 a) (FScalar.lit .F64 b)` or
`(IEEEFloat.sqrt .rne (ofBits n)).toNat`. `float_eval` closes the leaves:

1. it finds every maximal closed subterm of the goal that mentions the float layer (a constant
   declared in a module `Aeneas.Std.Float.*`) and whose type has a `ToExpr` and a `DecidableEq`
   instance;
2. it finds the subterm's value `v` by **compiled** evaluation (`evalExpr` of `toExpr t`);
3. it proves `t = v` by `of_decide_eq_true (Eq.refl true)`, added as an auxiliary lemma, so the
   **kernel** evaluates `decide (t = v)` itself. Nothing is trusted from the compiled evaluation:
   it only *finds* `v`. There is no `Lean.ofReduceBool` (this is not `native_decide`), and a
   disagreement between the compiler and the kernel is an error, not a proof;
4. it rewrites the goal with these equations. A goal `v = v` is closed by `rfl`; any other
   closed decidable goal left is decided the same way (compiled evaluation finds the answer, the
   kernel checks it), and `float_eval` fails with "the goal is false" when it is false.

Values are printed in canonical form (`toExpr`): a non-NaN Rust float is `FScalar.lit ty n`, a NaN
bit pattern is `FScalar.bits (IEEEFloat.ofBits n)`, the arithmetic NaN is `FScalar.nan`, a core
value is `IEEEFloat.ofBits n`. Terms with free variables (including an abstract `[Libm]`
instance) are not closed and are left alone.

This module needs only Lean core and the float layer (no Mathlib), so the replay of the M1 kernel
vectors (`aeneas-floats/m4a/lean`) builds it on its own.
-/

namespace Aeneas.Std

open Lean IEEE

/-! ## Values as expressions -/

deriving instance ToExpr for Ordering
deriving instance ToExpr for IEEE.Mode
deriving instance ToExpr for IEEE.IntResult
deriving instance ToExpr for FScalarTy
deriving instance ToExpr for FpCategory
deriving instance ToExpr for Outcome

instance IEEEFloat.instToExpr {e m : Nat} : ToExpr (IEEEFloat e m) where
  toExpr x := mkApp3 (mkConst ``IEEEFloat.ofBits) (toExpr e) (toExpr m) (toExpr x.toNat)
  toTypeExpr := mkApp2 (mkConst ``IEEEFloat) (toExpr e) (toExpr m)

instance FScalar.instToExpr {ty : FScalarTy} : ToExpr (FScalar ty) where
  toExpr
    | .nan => mkApp (mkConst ``FScalar.nan) (toExpr ty)
    | .bits x =>
      if x.isNaN then
        mkApp2 (mkConst ``FScalar.bits) (toExpr ty)
          (mkApp3 (mkConst ``IEEEFloat.ofBits) (mkApp (mkConst ``FScalarTy.e) (toExpr ty))
            (mkApp (mkConst ``FScalarTy.m) (toExpr ty)) (toExpr x.toNat))
      else mkApp2 (mkConst ``FScalar.lit) (toExpr ty) (toExpr x.toNat)
  toTypeExpr := mkApp (mkConst ``FScalar) (toExpr ty)

namespace FloatEval

open Meta Elab Tactic

/-- Constants of the float layer: declared in a module `Aeneas.Std.Float.*`. -/
meta def isFloatConst (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => (`Aeneas.Std.Float).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

meta def mentionsFloat (env : Environment) (e : Expr) : Bool :=
  (e.find? fun s => s.isConst && isFloatConst env s.constName!).isSome

/-- The value of a closed term, by compiled evaluation of `toExpr t`. -/
meta unsafe def evalValue (t ty : Expr) : MetaM (Option Expr) := do
  let .succ u ← getLevel ty | return none
  let some inst ← synthInstance? (mkApp (mkConst ``ToExpr [u]) ty) | return none
  try
    let v ← evalExpr Expr (mkConst ``Expr) (mkApp3 (mkConst ``ToExpr.toExpr [u]) ty inst t)
    return some v
  catch _ => return none

/-- `t = v`, proved by the kernel's evaluation of `decide (t = v)`. -/
meta def kernelEq (t v : Expr) : MetaM (Option Name) := do
  let eq ← mkEq t v
  let some dec ← synthInstance? (mkApp (mkConst ``Decidable) eq) | return none
  let pf := mkApp3 (mkConst ``of_decide_eq_true) eq dec
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  try
    some <$> mkAuxLemma (kind? := `float_eval) [] eq pf
  catch ex =>
    throwError "float_eval: the kernel does not confirm the compiled value of{indentExpr t}\nas{indentExpr v}\n{ex.toMessageData}"

/-- The equations of the maximal closed float subterms of `e`. -/
meta unsafe def collect (e : Expr) (acc : Array Name) : MetaM (Array Name) := do
  let env ← getEnv
  if e.hasLooseBVars || !mentionsFloat env e then return acc
  if !e.hasFVar && !e.hasMVar && !e.isSort && !(← isProp e) && !(← isType e) then
    let ty ← inferType e
    if !(← isProp ty) then
      if let some v ← evalValue e ty then
        if v == e then return acc   -- already a value
        if let some lem ← kernelEq e v then return acc.push lem
  match e with
  | .app f a => do collect a (← collect f acc)
  | .mdata _ b => collect b acc
  | _ => return acc

/-- A closed decidable goal: decide it (compiled evaluation finds the answer, the kernel checks
it). `false` when the goal is not closed or not decidable; an error when it is false. -/
meta unsafe def decideClosed (g : MVarId) : MetaM Bool := do
  let p ← instantiateMVars (← g.getType)
  if p.hasFVar || p.hasMVar then return false
  let some dec ← synthInstance? (mkApp (mkConst ``Decidable) p) | return false
  let b ← try evalExpr Bool (mkConst ``Bool) (mkApp2 (mkConst ``Decidable.decide) p dec)
    catch _ => return false
  unless b do throwError "float_eval: the goal is false:{indentExpr p}"
  let pf := mkApp3 (mkConst ``of_decide_eq_true) p dec
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  let lem ← try mkAuxLemma (kind? := `float_eval) [] p pf
    catch ex => throwError "float_eval: compiled evaluation decides{indentExpr p}\nbut the kernel \
      does not confirm it (a term that does not reduce in the kernel, such as `Result`'s `bind`?)\n\
      {ex.toMessageData}"
  g.assign (mkConst lem)
  return true

/-- The float equations of an expression, as simp theorems. -/
meta unsafe def equationsOf (e : Expr) (thms : SimpTheorems) : MetaM (SimpTheorems × Nat) := do
  let lems ← collect (← instantiateMVars e) #[]
  let mut thms := thms
  for l in lems do thms ← thms.addConst l
  return (thms, lems.size)

/-- `float_eval` (the goal) or `float_eval at h₁ … hₙ` (hypotheses): evaluate the closed float
terms (see the module doc). -/
syntax (name := floatEval) "float_eval" (" at" (ppSpace colGt ident)+)? : tactic

@[tactic floatEval] meta unsafe def evalFloatEval : Tactic := fun stx => withMainContext do
  let goal ← getMainGoal
  let hyps ← match stx[1].getArgs with
    | #[_, hs] => hs.getArgs.mapM fun h => return (← getLocalDeclFromUserName h.getId).fvarId
    | _ => pure #[]
  let atGoal := hyps.isEmpty
  let mut thms : SimpTheorems := {}
  let mut n := 0
  if atGoal then
    (thms, n) ← equationsOf (← goal.getType) thms
  else
    for h in hyps do
      let (t, k) ← equationsOf (← h.getType) thms
      thms := t; n := n + k
  if n = 0 then throwError "float_eval: no closed float term to evaluate"
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  match (← simpGoal goal ctx (fvarIdsToSimp := hyps) (simplifyTarget := atGoal)).1 with
  | none => replaceMainGoal []
  | some (_, g) =>
    if !atGoal then replaceMainGoal [g]; return
    -- the rewritten goal is often `v = v`: close it syntactically
    try g.refl; replaceMainGoal [] catch _ =>
      if ← decideClosed g then replaceMainGoal [] else replaceMainGoal [g]

end FloatEval
end Aeneas.Std
