import Lean

/-!
`#assert_standard_axioms ns` fails unless every constant in the namespace `ns` depends on no
axiom beyond `propext`, `Classical.choice` and `Quot.sound`: in particular on no `sorry`
(`sorryAx`) and on no external definition. Used by the tests whose translation must be
axiom-free, such as `FloatRecipeSmoke`.
-/

open Lean Elab Command in
/-- Fail unless every constant in the namespace `ns` depends on no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`. -/
elab "#assert_standard_axioms " ns:ident : command => do
  let ns := ns.getId
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let consts := (← getEnv).constants.fold (init := #[]) fun acc n _ =>
    if ns.isPrefixOf n && n != ns then acc.push n else acc
  if consts.isEmpty then throwError "no constant in the namespace {ns}"
  for c in consts do
    let other := (← collectAxioms c).filter (!standard.contains ·)
    unless other.isEmpty do throwError "{c} depends on the axioms {other}"
  logInfo m!"{consts.size} constants in {ns}: no axiom beyond propext, Classical.choice and \
    Quot.sound"
