module
public import Aeneas.Std.WP
public import Aeneas.Std.Float.Rust.Result
public import Aeneas.Std.Float.Lemmas.Outcome
public meta import Lean
public meta import Aeneas.Tactic.Step.Init
@[expose] public section

/-!
# `step` specs for the float layer, derived from the definitions (DESIGN.md §9 M4)

Every function of the Rust float layer and of the glue is a thin layer over the one below, and
its definition has one of three shapes. Each shape has one sound spec, which this file proves
once, generically:

| definition | spec | generic lemma |
|---|---|---|
| pure, `f xs := b` (no `Result`) | `lift (f xs) ⦃ z => z = b ⦄` | `spec_lift_eq` |
| `f xs := ok v` | `f xs ⦃ z => z = v ⦄` | `spec_ok_eq` |
| `f xs := o.toResult`, `o : Outcome α` | `o.isOk → f xs ⦃ z => o = .ok z ⦄` | `spec_toResult` |

The third is the honest spec of the class D/E/G operations (DESIGN.md §4.4): it asserts a value
only where the model predicts one (`Outcome.isOk`, whose exact domain per operation is in
`Lemmas/Outcome.lean`); elsewhere the call fails with `nondeterministic`, `undef` or `panic`, and
no spec claims anything.

`derive_float_step_specs in M` derives the spec of every function declared in module `M`,
unfolding the definition until one of the shapes appears (through the glue's own wrappers and
trait-instance projections), and registers it with `@[step]` under the name `f.spec`. Functions
that already have an `f.spec` (the hand-written ones) are skipped. Types, propositions, instances
and trait implementations are not functions and get no spec. `derive_float_step_spec t` does the
same for one term, which may be partially applied (`core.f64.F64.to_int_unchecked inst`).
-/

namespace Aeneas.Std.FloatStep

open Result WP

/-! ## The three generic specs -/

theorem spec_lift_eq {α : Type u} {x y : α} (h : x = y) : lift x ⦃ z => z = y ⦄ := by
  simp [lift, spec_ok, h]

theorem spec_ok_eq {α : Type u} {r : Result α} {v : α} (h : r = ok v) : r ⦃ z => z = v ⦄ := by
  simp [h, spec_ok]

theorem spec_toResult {α : Type u} {r : Result α} {o : Outcome α} (h : r = o.toResult)
    (ho : o.isOk = true) : r ⦃ z => o = .ok z ⦄ := by
  obtain ⟨a, rfl⟩ := Outcome.isOk_iff.1 ho
  simp [h, spec_ok]

/-- The spec of every `Outcome` lifted into `Result`: it registers `Outcome.toResult o` itself, so
any Rust-layer outcome that extraction lifts is covered. -/
@[step] theorem _root_.Aeneas.Std.Outcome.toResult.spec {α : Type u} (o : Outcome α)
    (ho : o.isOk = true) : o.toResult ⦃ z => o = .ok z ⦄ := spec_toResult rfl ho

/-! ## Deriving the spec of a definition -/

open Lean Meta Elab Command Term

/-- The shape a definition reduces to. -/
meta inductive Shape where
  | pure (body : Expr)
  | ok (v : Expr)
  | outcome (o : Expr)

/-- Unfold `e` (of type `Result α`) until it is `ok v` or `Outcome.toResult o`: one definition or
one reducible instance projection at a time, so the spec names the layer just below. -/
meta partial def resultShape (e : Expr) (fuel : Nat := 12) : MetaM (Option Shape) := do
  let e := (← instantiateMVars e).headBeta
  if e.isAppOfArity ``Result.ok 2 then return some (.ok e.appArg!)
  if e.isAppOfArity ``Outcome.toResult 2 then return some (.outcome e.appArg!)
  if fuel = 0 then return none
  if let some e' ← unfoldDefinition? e then return ← resultShape e' (fuel - 1)
  let e' ← whnfR e
  if e' != e then return ← resultShape e' (fuel - 1)
  return none

/-- The shape of `f xs`, where `ty` is its type. -/
meta def shapeOf (app ty : Expr) : MetaM (Option Shape) := do
  if ty.isAppOfArity ``Result 1 then resultShape app
  else
    match ← unfoldDefinition? app with
    | some b => return some (.pure (← instantiateMVars b).headBeta)
    | none => return some (.pure app)

/-- The spec statement and proof of `f xs` for the shape. -/
meta def mkSpec (app : Expr) : Shape → MetaM (Expr × Expr)
  | .pure b => do
    let stmt ← mkAppM ``WP.spec #[← mkAppM ``lift #[app], ← mkLam b]
    let pf ← mkAppOptM ``spec_lift_eq #[none, app, b, ← mkEqRefl app]
    return (stmt, pf)
  | .ok v => do
    let stmt ← mkAppM ``WP.spec #[app, ← mkLam v]
    let pf ← mkAppOptM ``spec_ok_eq #[none, app, v, ← mkEqRefl app]
    return (stmt, pf)
  | .outcome o => do
    let ho ← mkEq (← mkAppM ``Outcome.isOk #[o]) (mkConst ``Bool.true)
    let z := `z
    let post ← withLocalDeclD z (← inferType app).appArg! fun zv => do
      mkLambdaFVars #[zv] (← mkEq o (← mkAppM ``Outcome.ok #[zv]))
    let stmt ← withLocalDeclD `ho ho fun hv => do
      mkForallFVars #[hv] (← mkAppM ``WP.spec #[app, post])
    let pf ← withLocalDeclD `ho ho fun hv => do
      mkLambdaFVars #[hv] (← mkAppOptM ``spec_toResult #[none, app, o, ← mkEqRefl app, hv])
    return (stmt, pf)
where
  /-- `fun z => z = b`. -/
  mkLam (b : Expr) : MetaM Expr := do
    let ty ← inferType b
    withLocalDeclD `z ty fun zv => do mkLambdaFVars #[zv] (← mkEq zv b)

/-- Derive and add the spec of the term `f` (a function, possibly partially applied), under the
name `name`. Returns `false` when `f` has none of the three shapes. -/
meta def deriveSpec (f : Expr) (name : Name) (ref : Syntax) : TermElabM Bool := do
  let fty ← inferType f
  let ok ← forallTelescope fty fun xs ty => do
    let app := mkAppN f xs
    let some shape ← shapeOf app ty | return none
    let (stmt, pf) ← mkSpec app shape
    let stmt ← mkForallFVars xs stmt
    let pf ← mkLambdaFVars xs pf
    let stmt ← instantiateMVars stmt
    let pf ← instantiateMVars pf
    let lvls := (collectLevelParams {} stmt).params.toList
    return some (stmt, pf, lvls)
  let some (stmt, pf, lvls) := ok | return false
  addDecl <| .thmDecl { name, levelParams := lvls, type := stmt, value := pf }
  addDeclarationRangesFromSyntax name ref
  return true

/-- Register a spec with `step`. -/
meta def registerStep (name : Name) : CommandElabM Unit := do
  elabCommand (← `(attribute [step] $(mkIdent name)))

/-- Whether the constant is a function the spec derivation applies to: not a type, a
proposition, an instance, a reducible abbreviation (trait implementations, type abbreviations),
nor an auxiliary declaration. -/
meta def isSpecTarget (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some (.defnInfo info) := env.find? c | return false
  if c.isInternalDetail || isPrivateName c then return false
  if (← isInstance c) then return false
  if (← getReducibilityStatus c) == .reducible then return false
  if isAuxRecursor env c || isNoConfusion env c then return false
  let last := match c with | .str _ s => s | _ => ""
  if last.startsWith "match_" || last.startsWith "proof_" || last.startsWith "eq_" then return false
  -- generated by `deriving` handlers: constructor indices of inductives, instance bodies
  if (last == "ctorIdx" || last == "toCtorIdx" || last == "ofNat") && (env.find? c.getPrefix).any (·.isInductive) then
    return false
  if ← isInstance c.getPrefix then return false
  forallTelescope info.type fun _ ty => do
    let ty ← whnfR ty
    if ty.isSort then return false
    if (← isProp ty) then return false
    -- Outcome-valued Rust-layer functions are covered by `Outcome.toResult.spec`
    if ty.isAppOf ``Outcome then return false
    if (← inferType ty).isProp then return false
    return true

/-- `derive_float_step_spec t (as n)?`: the spec of one function term. -/
syntax (name := deriveFloatStepSpec) "derive_float_step_spec " term (" as " ident)? : command

@[command_elab deriveFloatStepSpec] meta def elabDeriveFloatStepSpec : CommandElab := fun stx => do
  let t := stx[1]
  let name ← liftTermElabM do
    -- an identifier is the constant itself, with its instance arguments (`[Libm]`) still bound
    let f ← if t.isIdent then do
        let c ← realizeGlobalConstNoOverloadWithInfo t
        mkConstWithLevelParams c
      else instantiateMVars (← elabTerm t none)
    let name ← match stx[2].getArgs with
      | #[_, n] => pure ((← getCurrNamespace) ++ n.getId)
      | _ => match f.getAppFn.constName? with
        | some c => pure (c ++ `spec)
        | none => throwError "derive_float_step_spec: cannot name the spec of {f}"
    unless ← deriveSpec f name t do
      throwError "derive_float_step_spec: {f} has no derivable shape; write its spec by hand"
    return name
  registerStep name

/-- `derive_float_step_specs in M`: the spec of every function declared in module `M` that does
not have one yet. -/
syntax (name := deriveFloatStepSpecs) "derive_float_step_specs " " in " ident : command

@[command_elab deriveFloatStepSpecs] meta def elabDeriveFloatStepSpecs : CommandElab := fun stx => do
  let mod := stx[2].getId
  let env ← getEnv
  let some idx := env.getModuleIdx? mod | throwError "derive_float_step_specs: unknown module {mod}"
  let names := env.header.moduleData[idx.toNat]!.constNames
  let mut n : Nat := 0
  let mut skipped : Array Name := #[]
  -- the specs already written in this file, by function (`f.spec`, `f.spec_I32`, …)
  let local_ := (← getEnv).constants.map₂.toList.map (·.1)
  let hasSpec (c : Name) : Bool := local_.any fun s => match s with
    | .str p n => p == c && (n == "spec" || n.startsWith "spec_")
    | _ => false
  for c in names do
    if (← getEnv).contains (c ++ `spec) || hasSpec c then continue
    unless ← liftTermElabM (isSpecTarget c) do continue
    let ok ← liftTermElabM do
      let f ← mkConstWithLevelParams c
      deriveSpec f (c ++ `spec) stx
    if ok then registerStep (c ++ `spec); n := n + 1 else skipped := skipped.push c
  unless skipped.isEmpty do
    throwError "derive_float_step_specs in {mod}: no derivable shape for {skipped}; write their specs by hand"
  logInfo m!"derive_float_step_specs in {mod}: {n} specs"

end Aeneas.Std.FloatStep
