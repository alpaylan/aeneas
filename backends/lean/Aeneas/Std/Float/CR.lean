module
public import Aeneas.Std.Float.CR.Ival
public import Aeneas.Std.Float.CR.Series
public import Aeneas.Std.Float.CR.Ziv
public import Aeneas.Std.Float.CR.Pi
public import Aeneas.Std.Float.CR.Trig
public import Aeneas.Std.Float.CR.Atan
public import Aeneas.Std.Float.CR.Hypot
public import Aeneas.Std.Float.CR.Funcs
public import Aeneas.Std.Float.CR.Instance
public import Aeneas.Std.Float.CR.Faithful

/-!
# The correctly rounded reference libm (DESIGN.md §5.2, milestone M5)

Kernel-computable and Mathlib-free, like the core it builds on:

- `Ival`: dyadic interval arithmetic with outward rounding;
- `Series`: enclosures of alternating series (the one series kind the functions use so far);
- `Ziv`: `locate` turns an enclosure into the core's `Located` input of `roundLocated`, and
  `ziv` refines under explicit fuel; outcomes are `Rounded.ok/exhausted/unimplemented`;
- `Pi`, `Trig`, `Atan`, `Hypot`: the functions, as enclosures (`Hypot` adds the square root
  of an interval);
- `Funcs`: the functions on bit patterns, with the IEEE special values;
- `Instance`: `Libm.correctlyRounded`;
- `Faithful`: the faithful set `{RD, RU}` of a call, for robust witnesses.

`CRSpec` (with Mathlib) proves the enclosures and the rounding step correct.
-/
