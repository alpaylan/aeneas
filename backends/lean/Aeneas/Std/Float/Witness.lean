module
public import Aeneas.Std.Float.Witness.Eval
public import Aeneas.Std.Float.Witness.EvalScalar
@[expose] public section

/-!
# Witness kit (DESIGN.md §7.6, §9 M4)

`float_eval` (`Witness/Eval.lean`) closes the closed float leaves of a goal, by compiled
evaluation checked by the kernel; `Witness/EvalScalar.lean` extends it to machine integers.
With the `step` specs (`Float/Specs`) and `loop_of_fuel` (`Aeneas/Std/LoopFuel.lean`), a witness
over extracted code is `step*` for the monadic skeleton and `float_eval` for the leaves.
-/
