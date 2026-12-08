module
public import Lean
public import Aeneas.Std.Float.Rust
public meta import Aeneas.Std.Float.Rust
@[expose] public section

/-!
# `float_eval`: closed float terms, evaluated by compiled code and checked by the kernel

DESIGN.md §7.6. A witness over extracted code splits into a monadic skeleton (`step`, `simp`) and
closed float *leaves* such as `FScalar.add (FScalar.lit .F64 0x3ff…) (FScalar.lit .F64 0x400…)`
or `FScalar.lt a b`. The simproc `float_eval` closes the leaves:

1. it **finds** the value `v` of a closed leaf `t` by running the compiled Lean code of the very
   definitions the kernel sees (`Lean.Meta.evalExpr`);
2. it rewrites `t` to `v` with the proof `of_decide_eq_true (Eq.refl true) : t = v`.

The proof is checked by the **kernel**, which evaluates `decide (t = v)` itself (with GMP for the
`Nat` operations), exactly as `decide +kernel` does. The compiled evaluation is only a search: a
wrong value would make the kernel reject the proof, never prove something false. No
`Lean.ofReduceBool` is involved, so this is not `native_decide`, and the elaborator never reduces
`t` (elaborator `decide`/`rfl` fail on these terms, DESIGN.md D4).

Use it as `simp only [↓float_eval]` (`↓`: top-down, so that the largest closed leaf is evaluated
in one step), alone or alongside other simp lemmas, or as the tactic `float_eval` (the same, on
the goal or at hypotheses). Without `↓` it still works, bottom-up, at the cost of one kernel check
per level of the leaf.

## Which terms are leaves

A term `t` is evaluated when
- it is closed: no free variables or metavariables (so a `[Libm]` instance variable, an unknown
  input or a symbolic float stops evaluation, as it must);
- its head is a definition of the float library (a module under `Aeneas.Std.Float`), and every
  constant it mentions comes from Lean's `Init`, the float library or Aeneas's scalar library
  (`floatEvalModules`): code the kernel evaluates by structural recursion;
- its type has a `Lean.ToExpr` instance (to read the value back as a term) and decidable
  equality: `FScalar ty`, `IEEEFloat e m`, `Bool`, `Nat`, `Int`, `Ordering`, `Option`, `Prod`,
  `List`, `Outcome`, `FpCategory`, `IntResult`, … (more instances, such as Aeneas's machine
  integers, are added in the modules that define them);
- it is not already a value, i.e. a term of the shape `toExpr` produces.

A closed **proposition** that mentions the float library and whose constants are all as above
(`FScalar.lit .F64 0x4000… ≠ FScalar.nan`, `a = b`, `lt a b = true ∧ …`) is *decided* the same
way: compiled evaluation of `decide p`, and the kernel-checked proof of `p = True` (or
`p = False`) by `of_decide_eq_true (Eq.refl true)`. So `float_eval` closes a true closed goal,
and the closed side conditions that `step` leaves, in one kernel check each.

User definitions are not unfolded: unfold them first (`simp only [f]`) if they should be
evaluated.

Values are printed as `FScalar.ofBits .F64 4607182418800017408` (the bits in decimal),
`FScalar.nan`, `IEEEFloat.ofBits n`, and the usual literals.
-/

namespace Aeneas.Std

open Lean Meta IEEE

/-! ## Reading values back as terms

`toExpr` gives the canonical term of each value. Equality of these canonical terms is syntactic,
so after `float_eval` two leaves with the same value become the same term. -/

instance : ToExpr Ordering where
  toExpr
    | .lt => mkConst ``Ordering.lt
    | .eq => mkConst ``Ordering.eq
    | .gt => mkConst ``Ordering.gt
  toTypeExpr := mkConst ``Ordering

instance : ToExpr FScalarTy where
  toExpr
    | .F16 => mkConst ``FScalarTy.F16
    | .F32 => mkConst ``FScalarTy.F32
    | .F64 => mkConst ``FScalarTy.F64
    | .F128 => mkConst ``FScalarTy.F128
  toTypeExpr := mkConst ``FScalarTy

instance {e m : Nat} : ToExpr (IEEEFloat e m) where
  toExpr x := mkApp3 (mkConst ``IEEEFloat.ofBits) (toExpr e) (toExpr m) (toExpr x.toNat)
  toTypeExpr := mkApp2 (mkConst ``IEEEFloat) (toExpr e) (toExpr m)

instance {ty : FScalarTy} : ToExpr (FScalar ty) where
  toExpr
    | .bits x => mkApp2 (mkConst ``FScalar.ofBits) (toExpr ty) (toExpr x.toNat)
    | .nan => mkApp (mkConst ``FScalar.nan) (toExpr ty)
  toTypeExpr := mkApp (mkConst ``FScalar) (toExpr ty)

instance {α : Type} [ToExpr α] : ToExpr (Outcome α) where
  toExpr
    | .ok a => mkApp2 (mkConst ``Outcome.ok [0]) (toTypeExpr α) (toExpr a)
    | .panic => mkApp (mkConst ``Outcome.panic [0]) (toTypeExpr α)
    | .undef => mkApp (mkConst ``Outcome.undef [0]) (toTypeExpr α)
    | .nondet => mkApp (mkConst ``Outcome.nondet [0]) (toTypeExpr α)
  toTypeExpr := mkApp (mkConst ``Outcome [0]) (toTypeExpr α)

instance : ToExpr FpCategory where
  toExpr
    | .Nan => mkConst ``FpCategory.Nan
    | .Infinite => mkConst ``FpCategory.Infinite
    | .Zero => mkConst ``FpCategory.Zero
    | .Subnormal => mkConst ``FpCategory.Subnormal
    | .Normal => mkConst ``FpCategory.Normal
  toTypeExpr := mkConst ``FpCategory

instance : ToExpr IntResult where
  toExpr
    | .nan => mkConst ``IntResult.nan
    | .inf s => mkApp (mkConst ``IntResult.inf) (toExpr s)
    | .int z => mkApp (mkConst ``IntResult.int) (toExpr z)
  toTypeExpr := mkConst ``IntResult

namespace FloatEval

/-- The modules whose definitions `float_eval` may run: Lean's `Init`, the float library, and
Aeneas's machine integers. Their definitions are kernel-computable by structural recursion (the
float library is audited for this, DESIGN.md §8.5). -/
meta def floatEvalModules : List Name := [`Init, `Aeneas.Std.Float, `Aeneas.Std.Scalar]

/-- The module that declares `c`, if it is imported. -/
meta def moduleOf? (env : Environment) (c : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? c
  env.header.moduleNames[idx.toNat]?

/-- `c` comes from one of `floatEvalModules`. -/
meta def isEvaluable (env : Environment) (c : Name) : Bool :=
  match moduleOf? env c with
  | some m => floatEvalModules.any (·.isPrefixOf m)
  | none => false

/-- `c` is a definition of the float library. -/
meta def isFloatHead (env : Environment) (c : Name) : Bool :=
  match moduleOf? env c with
  | some m => (`Aeneas.Std.Float).isPrefixOf m
  | none => false

/-- Constants whose values depend on the platform: terms mentioning them are not evaluated. -/
meta def platformDependent : List Name :=
  [`Aeneas.Std.UScalarTy.Usize, `Aeneas.Std.IScalarTy.Isize, `System.Platform.numBits]

/-- The heads of the canonical value terms that are not constructors. -/
meta def valueHeads : List Name :=
  [``OfNat.ofNat, ``Neg.neg, ``FScalar.ofBits, ``IEEEFloat.ofBits, ``BitVec.ofNat, ``BitVec.ofInt]

/-- `e` is a value: a literal, or a constructor (or a head of `valueHeads`) applied to types,
instances, proofs and values. -/
meta partial def isValue (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if e.isRawNatLit || e.isStringLit then return true
  let .const c _ := e.getAppFn | return false
  let env ← getEnv
  unless env.isConstructor c || valueHeads.contains c do return false
  e.getAppArgs.allM fun a => do
    if ← isType a <||> isProof a then return true
    if (← isClass? (← inferType a)).isSome then return true
    isValue a

/-- The value of the closed term `e : α`, found by compiled evaluation, with the kernel-checked
proof `e = v`. `none` if `e` cannot be evaluated or read back.

`unsafe` because `Lean.Meta.evalExpr` is: running compiled code is outside the logic. This is
the only unsafe step, and it only proposes `v`; the proof does not depend on it. -/
meta unsafe def evaluate (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let α ← instantiateMVars (← inferType e)
  let some toExprInst ← synthInstance? (mkApp (mkConst ``ToExpr [0]) α) | return none
  let some v ← (some <$> Lean.Meta.evalExpr Expr (mkConst ``Expr) (mkApp3 (mkConst ``ToExpr.toExpr [0]) α toExprInst e))
      <|> pure none
    | return none
  let eq ← mkEq e v
  let some dec ← synthInstance? (mkApp (mkConst ``Decidable) eq) | return none
  let rflTrue := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  return some (v, mkApp3 (mkConst ``of_decide_eq_true) eq dec rflTrue)

/-- The decision of the closed proposition `p`, found by compiled evaluation of `decide p`, with
the kernel-checked proof of `p = True` or `p = False`. `none` if `p` is not decidable. -/
meta unsafe def decideProp (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let some dec ← synthInstance? (mkApp (mkConst ``Decidable) p) | return none
  let some b ← (some <$> Lean.Meta.evalExpr Bool (mkConst ``Bool)
      (mkApp2 (mkConst ``Decidable.decide) p dec)) <|> pure none
    | return none
  let rfl (b : Name) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst b)
  if b then
    let h := mkApp3 (mkConst ``of_decide_eq_true) p dec (rfl ``Bool.true)
    return some (mkConst ``True, mkApp2 (mkConst ``eq_true) p h)
  else
    let h := mkApp3 (mkConst ``of_decide_eq_false) p dec (rfl ``Bool.false)
    return some (mkConst ``False, mkApp2 (mkConst ``eq_false) p h)

/-- What `float_eval` does with a term. -/
meta inductive Leaf where
  /-- Not evaluated (open, foreign, a function, a type, a proof, …). -/
  | no
  /-- A closed term of a data type with a float-library head: evaluated to a value. -/
  | term
  /-- A closed decidable proposition about float-library terms: decided. -/
  | prop

/-- Classify `e` (see the module documentation). -/
meta def leafKind (e : Expr) : MetaM Leaf := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return .no
  let env ← getEnv
  let cs := e.getUsedConstants
  unless cs.all (isEvaluable env) do return .no
  -- The width of `usize`/`isize` is `System.Platform.numBits`, which the kernel does not reduce.
  if cs.any platformDependent.contains then return .no
  let α ← whnfR (← inferType e)
  if α.isProp then
    -- A proposition (`a = b`, `x ≠ nan`, `lt a b = true ∧ …`) that mentions the float library.
    return if cs.any (isFloatHead env) then .prop else .no
  let .const c _ := e.getAppFn | return .no
  unless isFloatHead env c do return .no
  -- Only fully applied terms of a data type (not functions, types or proofs).
  if α.isForall || α.isSort then return .no
  if ← isProp α then return .no
  return .term

end FloatEval

open FloatEval in
/-- Evaluate closed float leaves by compiled code; each rewrite `t = v` is proved by
`of_decide_eq_true (Eq.refl true)`, checked by the kernel. See the module documentation. -/
meta unsafe def float_eval : Simp.Simproc := fun e => do
  match ← leafKind e with
  | .no => return .continue
  | .prop =>
    match ← decideProp e with
    | some (v, prf) => return .done { expr := v, proof? := some prf }
    | none => return .continue
  | .term =>
    if ← isValue e then return .done { expr := e }
    match ← evaluate e with
    | some (v, prf) => return .done { expr := v, proof? := some prf }
    | none => return .continue

simproc_pattern% _ => float_eval

/-- `float_eval`: `simp only [↓float_eval]`, on the goal or at the given locations. -/
macro "float_eval" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [↓float_eval] $[$loc]?)

end Aeneas.Std
