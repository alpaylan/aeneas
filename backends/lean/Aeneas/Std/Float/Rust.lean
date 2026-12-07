module
public import Aeneas.Std.Float.Rust.Ty
public import Aeneas.Std.Float.Rust.Nondet
public import Aeneas.Std.Float.Rust.Arith
public import Aeneas.Std.Float.Rust.Cmp
public import Aeneas.Std.Float.Rust.Casts
public import Aeneas.Std.Float.Rust.Intrinsics
public import Aeneas.Std.Float.Rust.Bits
public import Aeneas.Std.Float.Rust.Consts
public import Aeneas.Std.Float.Rust.Methods
public import Aeneas.Std.Float.Rust.Libm

/-!
# Rust float semantics (layer 2 of DESIGN.md §2–§6)

The pure, kernel-computable semantics of Rust's `f16`, `f32`, `f64` and `f128` over the IEEE
core (`Aeneas.Std.Float.IEEE`). It imports neither Mathlib nor Aeneas's `Result`; the compiled
L2a checker tests exactly these definitions against Rust.

- `Ty`: `FScalar ty ::= bits x | nan`, literals, the NaN rule for arithmetic.
- `Nondet`: `Outcome` and the choice combinator `choose`.
- `Arith`, `Cmp`, `Casts`: operators, comparisons, `as` casts.
- `Intrinsics`: the IEEE-specified intrinsics, the model boundary.
- `Bits`: bits, bytes, signs, classification, `total_cmp`.
- `Consts`, `Methods`, `Libm`: constants, surface methods, libm-backed methods.

`Rust/Result.lean` (not imported here) lifts `Outcome` into Aeneas's `Result`.
-/
