module
public import Aeneas.Std.Float.Witness.Eval
public import Aeneas.Std.Float.Witness.Loop
public import Aeneas.Std.Float.Witness.Agree

/-!
# The witness kit (DESIGN.md §7.6)

- `Eval`: `float_eval`, closed float terms found by compiled evaluation and checked by the kernel.
- `Loop`: `loopFuel` and `loop_of_fuel`, evaluating `loop` by structural recursion.
- `Agree`: the lemmas of `≐`, from `step` specs to agreement claims.
-/
