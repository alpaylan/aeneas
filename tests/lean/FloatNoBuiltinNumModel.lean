import StandardAxioms
import FloatNoBuiltinNumModel.Types
import FloatNoBuiltinNumModel.Funs

/-!
The float items that keep their model under `-no-builtin core::num::*`
(`tests/src/float_no_builtin_num_model.rs`): the translation calls the models, the `#guard`s
of its `#[verify::test]` functions hold, and it depends on no axiom beyond `propext`,
`Classical.choice` and `Quot.sound` (the models do not add any).
-/

#assert_standard_axioms float_no_builtin_num_model
