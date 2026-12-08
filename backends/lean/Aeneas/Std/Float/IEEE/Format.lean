module
public import Aeneas.Std.Float.IEEE.Pow2
@[expose] public section

/-!
# IEEE-754 binary formats: parameters

A binary interchange format is determined by two numbers:
- `e`, the width of the biased exponent field;
- `m`, the width of the trailing significand field.

Its precision is `p = m + 1`. Rust's types are instances: `f16 = (5, 10)`, `f32 = (8, 23)`,
`f64 = (11, 52)`, `f128 = (15, 112)`. So are bfloat16 `(8, 7)` and the tiny formats used for
exhaustive testing.

Everything in `Aeneas.Std.IEEE` is generic in `(e, m)` and computable by the kernel: only `Nat`
and `Int` arithmetic, with no well-founded recursion, `partial`, `opaque` or `implemented_by`.
-/

namespace Aeneas.Std.IEEE

/-- The exponent bias `2^(e-1) - 1`. -/
def bias (e : Nat) : Int := ((2 ^ (e - 1) : Nat) : Int) - 1

/-- The largest unbiased exponent of a finite value. -/
def emax (e : Nat) : Int := bias e

/-- The smallest unbiased exponent of a normal value. -/
def emin (e : Nat) : Int := 1 - bias e

/-- The quantum exponent of subnormals: every finite value is an integer multiple of
`2^(qmin e m)`. -/
def qmin (e m : Nat) : Int := emin e - m

/-- The formats the core is meant for. With `e ≥ 2` there are normal values, and with `m ≥ 1` a
NaN can be distinguished from an infinity. -/
def WellFormed (e m : Nat) : Prop := 2 ≤ e ∧ 1 ≤ m

end Aeneas.Std.IEEE
