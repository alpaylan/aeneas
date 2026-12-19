module
public import Aeneas.Std.Float.Rust.Arith
@[expose] public section

/-!
# The functions Rust leaves to libm (DESIGN.md §5)

IEEE does not specify these, and Rust documents their precision as unspecified and possibly
varying "by platform, Rust version, and … within the same execution". They are the fields of a
class, threaded as `[Libm]`; claims quantify over every instance (assumption A-LIBM-DET:
within one execution each is a function of its arguments). Concrete instances (a correctly
rounded reference, the extracted `libm` crate) come in M5/M7.

The fields are exactly the intrinsics and C functions that the f32/f64 methods of `std` call
(`library/std/src/num/f32.rs`, `f64.rs`, and core's `math` module, nightly-2026-11-25), one field
per function, generic in the type. The methods that std defines *over* them are transcribed
below. The f16/f128 versions of these methods are unstable and not modelled yet (DESIGN.md Q8).
-/

namespace Aeneas.Std

class Libm where
  /-- `intrinsics::powif32/64` (`powi`). -/
  powi {ty : FScalarTy} : FScalar ty → Int → FScalar ty
  /-- `intrinsics::powf32/64` (`powf`). -/
  powf {ty : FScalarTy} : FScalar ty → FScalar ty → FScalar ty
  /-- `intrinsics::expf32/64` (`exp`). -/
  exp {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `intrinsics::exp2f32/64` (`exp2`). -/
  exp2 {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `intrinsics::logf32/64` (`ln`). -/
  log {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `intrinsics::log2f32/64` (`log2`). -/
  log2 {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `intrinsics::log10f32/64` (`log10`). -/
  log10 {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `intrinsics::sinf32/64` (`sin`). -/
  sin {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `intrinsics::cosf32/64` (`cos`). -/
  cos {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::tanf`/`tan`. -/
  tan {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::asinf`/`asin`. -/
  asin {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::acosf`/`acos`. -/
  acos {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::atanf`/`atan`. -/
  atan {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::atan2f`/`atan2`. -/
  atan2 {ty : FScalarTy} : FScalar ty → FScalar ty → FScalar ty
  /-- `cmath::expm1f`/`expm1` (`exp_m1`). -/
  expm1 {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::log1pf`/`log1p` (`ln_1p`). -/
  log1p {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::sinhf`/`sinh`. -/
  sinh {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::coshf`/`cosh`. -/
  cosh {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::tanhf`/`tanh`. -/
  tanh {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::asinhf`/`asinh`. -/
  asinh {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::acoshf`/`acosh`. -/
  acosh {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::hypotf`/`hypot`. -/
  hypot {ty : FScalarTy} : FScalar ty → FScalar ty → FScalar ty
  /-- `libm::cbrtf`/`cbrt` (`cbrt`). -/
  cbrt {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `libm::fdimf`/`fdim` (the deprecated `abs_sub`). -/
  fdim {ty : FScalarTy} : FScalar ty → FScalar ty → FScalar ty
  /-- `cmath::tgammaf`/`tgamma` (`gamma`). -/
  tgamma {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::lgammaf_r`/`lgamma_r` (`ln_gamma`): the value and the sign of Γ. -/
  lgammaR {ty : FScalarTy} : FScalar ty → FScalar ty × Int
  /-- `cmath::erff`/`erf`. -/
  erf {ty : FScalarTy} : FScalar ty → FScalar ty
  /-- `cmath::erfcf`/`erfc`. -/
  erfc {ty : FScalarTy} : FScalar ty → FScalar ty

namespace FScalar

variable [Libm] {ty : FScalarTy}

/-- `log`: "`self.ln() / base.ln()`". -/
def logBase (x base : FScalar ty) : FScalar ty := div (Libm.log x) (Libm.log base)

/-- `sin_cos`: "`(self.sin(), self.cos())`". -/
def sinCos (x : FScalar ty) : FScalar ty × FScalar ty := (Libm.sin x, Libm.cos x)

/-- `atanh`: "`0.5 * ((2.0 * self) / (1.0 - self)).ln_1p()`". -/
def atanh (x : FScalar ty) : FScalar ty :=
  let one : FScalar ty := .bits (IEEE.IEEEFloat.ofInt .rne 1)
  let two : FScalar ty := .bits (IEEE.IEEEFloat.ofInt .rne 2)
  let half : FScalar ty := div one two
  mul half (Libm.log1p (div (mul two x) (sub one x)))

end FScalar
end Aeneas.Std
