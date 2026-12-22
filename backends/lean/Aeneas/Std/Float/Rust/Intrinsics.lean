module
public import Aeneas.Std.Float.Rust.Arith
public import Aeneas.Std.Float.Rust.Cmp
public import Aeneas.Std.Float.Rust.Nondet
@[expose] public section

/-!
# The float intrinsics: the model boundary (DESIGN.md D12)

Rust's float methods bottom out in a few dozen intrinsics (`core::intrinsics`). Those that IEEE
specifies are modelled here, each with the documentation it implements. The surface methods
(`Methods.lean`) are transcriptions of their core/std source over these.

Source: `library/core/src/intrinsics/mod.rs` of the Charon-pinned toolchain nightly-2026-11-25.
-/

namespace Aeneas.Std.FScalar

open IEEE

variable {ty : FScalarTy}

/-! ## Bitwise sign operations (class B) -/

/-- `fabs`: "`T::from_bits(x.to_bits() & !T::SIGN_MASK)`". The sign of an arithmetic NaN is the
only unknown part that `fabs` fixes; its payload stays unknown, so `fabs nan = nan` (a sound
imprecision, DESIGN.md §4.2). -/
def fabs : FScalar ty → FScalar ty
  | .bits x => .bits x.abs
  | .nan => .nan

/-- `copysign`: "`T::from_bits((x.to_bits() & !T::SIGN_MASK) | (y.to_bits() & T::SIGN_MASK))`".
Copying the sign *of* an arithmetic NaN gives `|x|` or `-|x|`, a choice (class E). Copying a
sign *onto* one gives a NaN with unknown payload, `nan`. -/
def copysign : FScalar ty → FScalar ty → Outcome (FScalar ty)
  | .nan, _ => .ok .nan
  | .bits x, .bits y => .ok (.bits (x.copySign y))
  | .bits x, .nan => choose (.bits x.abs) [.bits x.abs.neg]

/-! ## Rounding to an integral value, square root, fused multiply-add (class A)

`floor`, `ceil`, `trunc`, `round` (ties away from zero) and `round_ties_even` are IEEE
roundToIntegral in the modes towards −∞, towards +∞, towards zero, ties-to-away and
ties-to-even. `sqrt` is "the rounded infinite-precision result … specified by IEEE 754 as
`squareRoot` and guaranteed not to change" (std docs). `fma` (`mul_add`) is IEEE
fusedMultiplyAdd, rounded once. -/

def floor (x : FScalar ty) : FScalar ty := arith1 (IEEEFloat.roundToIntegral .rdn) x
def ceil (x : FScalar ty) : FScalar ty := arith1 (IEEEFloat.roundToIntegral .rup) x
def trunc (x : FScalar ty) : FScalar ty := arith1 (IEEEFloat.roundToIntegral .rtz) x
def round (x : FScalar ty) : FScalar ty := arith1 (IEEEFloat.roundToIntegral .rna) x
def roundTiesEven (x : FScalar ty) : FScalar ty := arith1 (IEEEFloat.roundToIntegral .rne) x
def sqrt (x : FScalar ty) : FScalar ty := arith1 (IEEEFloat.sqrt .rne) x
def fma (x y z : FScalar ty) : FScalar ty := arith3 (IEEEFloat.fma .rne) x y z

/-! ## Minimum and maximum -/

/-- `minimum_number_nsz` (Rust's `min`): "If one of the arguments is NaN (quiet or signaling),
then the other argument is returned. If both arguments are NaN, returns NaN. If the inputs
compare equal (such as for the case of `+0.0` and `-0.0`), either input may be returned
non-deterministically." The last case is a `choose` (class D); it is determined unless the
operands are `+0.0` and `-0.0`. -/
def minimumNumberNsz (x y : FScalar ty) : Outcome (FScalar ty) :=
  if x.isNaN then .ok (if y.isNaN then .nan else y)
  else if y.isNaN then .ok x
  else match partialCmp x y with
    | some .lt => .ok x
    | some .gt => .ok y
    | _ => choose x [y]

/-- `maximum_number_nsz` (Rust's `max`), as `minimumNumberNsz` with the order reversed. -/
def maximumNumberNsz (x y : FScalar ty) : Outcome (FScalar ty) :=
  if x.isNaN then .ok (if y.isNaN then .nan else y)
  else if y.isNaN then .ok x
  else match partialCmp x y with
    | some .gt => .ok x
    | some .lt => .ok y
    | _ => choose x [y]

/-- The sign bit of a value that is not the arithmetic NaN. -/
def signBit : FScalar ty → Bool
  | .bits x => x.sign
  | .nan => false

/-- `minimum` (IEEE 754-2019 minimum, unstable `f32::minimum`): NaN-propagating, and `-0.0` is
less than `+0.0`. Source: "`if x < y { x } else if y < x { y } else if x == y { if
x.is_sign_negative() && y.is_sign_positive() { x } else { y } } else { x + y }`". The `x == y`
branch only sees non-NaN operands, whose signs are known. -/
def minimum (x y : FScalar ty) : FScalar ty :=
  if lt x y then x else if lt y x then y
  else if eq x y then (if signBit x && !signBit y then x else y)
  else add x y

/-- `maximum` (IEEE 754-2019 maximum), as `minimum` with the order reversed. -/
def maximum (x y : FScalar ty) : FScalar ty :=
  if gt x y then x else if gt y x then y
  else if eq x y then (if !signBit x && signBit y then x else y)
  else add x y

end Aeneas.Std.FScalar
