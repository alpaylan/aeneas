module
public import Aeneas.Std.Float.Rust.Intrinsics
public import Aeneas.Std.Float.Rust.Casts
public import Aeneas.Std.Float.Rust.Consts
@[expose] public section

/-!
# Surface methods, transcribed from their core/std source (DESIGN.md Q5)

Each definition quotes the body it transcribes, from `library/core/src/num/f32.rs` (and the
`f16`/`f64`/`f128` files, which differ only where noted) and `library/core/src/num/f32.rs`'s
`math` module, nightly-2026-11-25. The transcriptions use the operations of the other files, so
the NaN rule and the nondeterminism points come from there. Methods that call into libm are in
`Libm.lean`.
-/

namespace Aeneas.Std.FScalar

open IEEE

variable {ty : FScalarTy}

/-- The exact literal `1.0`. -/
def one (ty : FScalarTy) : FScalar ty := ofInt ty 1

/-- The exact literal `0.0`. -/
def zero (ty : FScalarTy) : FScalar ty := ofInt ty 0

/-- The exact literal `0.5`. -/
def half (ty : FScalarTy) : FScalar ty := .bits (IEEEFloat.ofFields false (bias ty.e - 1).toNat 0)

/-- `abs`: "`intrinsics::fabs(self)`". -/
def abs (x : FScalar ty) : FScalar ty := fabs x

/-- `signum`: "`if self.is_nan() { Self::NAN } else { 1.0_f32.copysign(self) }`". `copysign`
from a non-NaN value is determined, so `signum` is pure. -/
def signum : FScalar ty → FScalar ty
  | .bits x => if x.isNaN then .nan else .bits ((IEEEFloat.ofInt .rne 1).copySign x)
  | .nan => .nan

/-- `min`: "`intrinsics::minimum_number_nsz(self, other)`" (class D). -/
def min (x y : FScalar ty) : Outcome (FScalar ty) := minimumNumberNsz x y

/-- `max`: "`intrinsics::maximum_number_nsz(self, other)`" (class D). -/
def max (x y : FScalar ty) : Outcome (FScalar ty) := maximumNumberNsz x y

/-- `mul_add`: "`intrinsics::fmaf32(self, a, b)`". -/
def mulAdd (x a b : FScalar ty) : FScalar ty := fma x a b

/-- `clamp`: "`const_assert!(min <= max, "min > max, or either was NaN", …); if self < min { self
= min; } if self > max { self = max; } self`". The assertion panics at run time. -/
def clamp (x lo hi : FScalar ty) : Outcome (FScalar ty) :=
  if !le lo hi then .panic else
  let x := if lt x lo then lo else x
  let x := if gt x hi then hi else x
  .ok x

/-- `rem_euclid`: "`let r = x % rhs; if r < 0.0 { r + rhs.abs() } else { r }`". -/
def remEuclid (x rhs : FScalar ty) : FScalar ty :=
  let r := rem x rhs
  if lt r (zero ty) then add r (abs rhs) else r

/-- `div_euclid`: "`let q = trunc(x / rhs); if x % rhs < 0.0 { return if rhs > 0.0 { q - 1.0 }
else { q + 1.0 }; } q`". -/
def divEuclid (x rhs : FScalar ty) : FScalar ty :=
  let q := trunc (div x rhs)
  if lt (rem x rhs) (zero ty) then (if gt rhs (zero ty) then sub q (one ty) else add q (one ty))
  else q

/-- `fract`: "`x - trunc(x)`". -/
def fract (x : FScalar ty) : FScalar ty := sub x (trunc x)

/-- `recip`: "`1.0 / self`". -/
def recip (x : FScalar ty) : FScalar ty := div (one ty) x

/-- The constant `to_degrees` multiplies by: a literal for f16 and f32
(`57.2957795130823208767981548141051703`), `180.0 / consts::PI` for f64 and f128. -/
def pisIn180 : (ty : FScalarTy) → FScalar ty
  | .F16 => lit .F16 0x5329
  | .F32 => lit .F32 0x42652ee1
  | .F64 => div (ofInt .F64 180) (PI .F64)
  | .F128 => div (ofInt .F128 180) (PI .F128)

/-- The constant `to_radians` multiplies by: `consts::PI / 180.0` for f32 and f64, a literal for
f16 and f128 (`0.017453292519943295769236907684886…`). -/
def radsPerDeg : (ty : FScalarTy) → FScalar ty
  | .F16 => lit .F16 0x2478
  | .F32 => div (PI .F32) (ofInt .F32 180)
  | .F64 => div (PI .F64) (ofInt .F64 180)
  | .F128 => lit .F128 0x3ff91df46a2529d3915c1d8becdd290c

/-- `to_degrees`: "`self * PIS_IN_180`". -/
def toDegrees (x : FScalar ty) : FScalar ty := mul x (pisIn180 ty)

/-- `to_radians`: "`self * RADS_PER_DEG`". -/
def toRadians (x : FScalar ty) : FScalar ty := mul x (radsPerDeg ty)

/-- The portable `midpoint` (f16, f64, f128, and f32 on other targets): "`const HI: f32 =
f32::MAX * 0.5; … if abs_a <= HI && abs_b <= HI { (a + b) * 0.5 } else { (a * 0.5) + (b * 0.5)
}`". -/
def midpointPortable (a b : FScalar ty) : FScalar ty :=
  let hi := mul (MAX ty) (half ty)
  if le (abs a) hi && le (abs b) hi then mul (add a b) (half ty)
  else add (mul a (half ty)) (mul b (half ty))

/-- `midpoint`. For f32 on x86_64 and aarch64 (the model's targets) the source is
"`((self as f64 + other as f64) * 0.5) as f32`"; the other types use `midpointPortable`. -/
def midpoint {ty : FScalarTy} (a b : FScalar ty) : FScalar ty :=
  match ty, a, b with
  | .F32, a, b => cast .F32 (mul (add (cast .F64 a) (cast .F64 b)) (half .F64))
  | _, a, b => midpointPortable a b

end Aeneas.Std.FScalar
