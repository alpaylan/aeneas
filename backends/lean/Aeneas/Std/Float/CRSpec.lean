module
public import Aeneas.Std.Float.CRSpec.Ival
public import Aeneas.Std.Float.CRSpec.Ziv
public import Aeneas.Std.Float.CRSpec.Series
public import Aeneas.Std.Float.CRSpec.Pi
public import Aeneas.Std.Float.CRSpec.Trig
public import Aeneas.Std.Float.CRSpec.Atan
public import Aeneas.Std.Float.CRSpec.Hypot
public import Aeneas.Std.Float.CRSpec.Funcs
public import Aeneas.Std.Float.CRSpec.Faithful

/-!
# Correctness of the correctly rounded reference libm (milestone M5)

- `Ival`: every interval operation is sound (`Ival.Contains`);
- `Ziv`: `locate` produces a `Located` that denotes and is guarded, so a produced result is
  `roundReal .rne v` for any `v` the enclosure contains (`roundEnclosure_eq`);
- `Series`: alternating-series enclosures (Leibniz bound) and the sin, cos, arctan series;
- `Pi`: Machin's formula; the cached table is kernel-checked against `piMachin`;
- `Trig`, `Atan`, `Hypot`: the function enclosures contain `Real.sin`, `Real.cos`, `atan2R`,
  `Real.sqrt (x² + y²)`;
- `Funcs`: on bit patterns, every `.ok` result is the correct rounding of the real function,
  and `Libm.correctlyRounded` agrees with it whenever the outcome is decided;
- `Faithful`: robust witnesses, a finite case split over the faithful set `{RD, RU}`.
-/
