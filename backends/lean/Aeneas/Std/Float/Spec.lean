module
public import Aeneas.Std.Float.Spec.Grid
public import Aeneas.Std.Float.Spec.Value
public import Aeneas.Std.Float.Spec.Round
public import Aeneas.Std.Float.Spec.Exact
public import Aeneas.Std.Float.Spec.Isqrt
public import Aeneas.Std.Float.Spec.DivSqrt
public import Aeneas.Std.Float.Spec.Ops
public import Aeneas.Std.Float.Spec.Fields
public import Aeneas.Std.Float.Spec.Encode
public import Aeneas.Std.Float.Spec.Correct
public import Aeneas.Std.Float.Spec.Zeros

/-!
# The IEEE core, specified over the reals (lemma library)

The core (`Aeneas.Std.Float.IEEE`) computes with integers only. This library, which uses
Mathlib, says what it computes:

- `Value`, `Grid`: the real value of a bit pattern and of a located result, and rounding a real to
  an integer grid (`gridRound`);
- `Round`: `roundReal`, the rounding of a real into the format, and `roundLocated_eq` — the core's
  rounding of a located value is `roundReal` of the real it stands for;
- `Exact`, `DivSqrt`, `Isqrt`: every exact operation is exact, or correctly located with enough
  guard bits; `isqrt n = Nat.sqrt n`;
- `Ops`: **every operation is `roundReal` of its real result** (`add_eq`, …, `toInt_eq`);
- `Zeros`: exact zero results and their signs (IEEE §6.3), division by zero, `0/0`, `√` of a
  negative;
- `Fields`, `Encode`, `Correct`: **`roundReal` is the correctly rounded value** in every mode,
  with overflow, underflow and signed zeros (`roundReal_rdn`, `roundReal_rup`,
  `roundReal_rtz_eq`, `roundReal_nearest`, `roundReal_nearest_inf`, the tie rules and
  `roundReal_sign`).

The formats are those with `2 ≤ e`; Rust's all are.
-/
