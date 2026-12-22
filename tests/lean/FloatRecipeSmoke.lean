import StandardAxioms
import FloatRecipeSmoke.Types
import FloatRecipeSmoke.Funs

/-!
The float smoke test of the service's recipe (`tests/src/float_recipe_smoke.rs`): its
translation builds, the `#guard`s of its `#[verify::test]` functions hold, and no definition of
the crate depends on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`: in
particular on no `sorry` and on no external definition.
-/

#assert_standard_axioms float_recipe_smoke
