module
public import Aeneas.Extract
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Float.Rust
@[expose] public section

/-!
# The transcendental methods of `f32` and `f64`

Rust leaves these to the platform's libm (DESIGN.md §5): the model is a class field of
`[Libm]`, and the generated files of crates that use floats bind `variable [Aeneas.Std.Libm]`.
Composite std bodies (`log`, `sin_cos`, `atanh`) are the Rust float layer's transcriptions.
-/

namespace Aeneas.Std

open Result

/- `Libm` is deliberately never a global instance: claims quantify over every libm
(DESIGN.md §5.2). Mathlib's linter asks for one, as the binder has no free variable. -/
set_option linter.concreteInstances false

variable [Libm]

/-! ## `f32` -/

@[rust_fun "std::f32::{f32}::exp" -canFail]
def std.f32.F32.exp (x : F32) : F32 :=
  Libm.exp x

@[rust_fun "std::f32::{f32}::exp2" -canFail]
def std.f32.F32.exp2 (x : F32) : F32 :=
  Libm.exp2 x

@[rust_fun "std::f32::{f32}::ln" -canFail]
def std.f32.F32.ln (x : F32) : F32 :=
  Libm.log x

@[rust_fun "std::f32::{f32}::log2" -canFail]
def std.f32.F32.log2 (x : F32) : F32 :=
  Libm.log2 x

@[rust_fun "std::f32::{f32}::log10" -canFail]
def std.f32.F32.log10 (x : F32) : F32 :=
  Libm.log10 x

@[rust_fun "std::f32::{f32}::cbrt" -canFail]
def std.f32.F32.cbrt (x : F32) : F32 :=
  Libm.cbrt x

@[rust_fun "std::f32::{f32}::sin" -canFail]
def std.f32.F32.sin (x : F32) : F32 :=
  Libm.sin x

@[rust_fun "std::f32::{f32}::cos" -canFail]
def std.f32.F32.cos (x : F32) : F32 :=
  Libm.cos x

@[rust_fun "std::f32::{f32}::tan" -canFail]
def std.f32.F32.tan (x : F32) : F32 :=
  Libm.tan x

@[rust_fun "std::f32::{f32}::asin" -canFail]
def std.f32.F32.asin (x : F32) : F32 :=
  Libm.asin x

@[rust_fun "std::f32::{f32}::acos" -canFail]
def std.f32.F32.acos (x : F32) : F32 :=
  Libm.acos x

@[rust_fun "std::f32::{f32}::atan" -canFail]
def std.f32.F32.atan (x : F32) : F32 :=
  Libm.atan x

@[rust_fun "std::f32::{f32}::exp_m1" -canFail]
def std.f32.F32.exp_m1 (x : F32) : F32 :=
  Libm.expm1 x

@[rust_fun "std::f32::{f32}::ln_1p" -canFail]
def std.f32.F32.ln_1p (x : F32) : F32 :=
  Libm.log1p x

@[rust_fun "std::f32::{f32}::sinh" -canFail]
def std.f32.F32.sinh (x : F32) : F32 :=
  Libm.sinh x

@[rust_fun "std::f32::{f32}::cosh" -canFail]
def std.f32.F32.cosh (x : F32) : F32 :=
  Libm.cosh x

@[rust_fun "std::f32::{f32}::tanh" -canFail]
def std.f32.F32.tanh (x : F32) : F32 :=
  Libm.tanh x

@[rust_fun "std::f32::{f32}::asinh" -canFail]
def std.f32.F32.asinh (x : F32) : F32 :=
  Libm.asinh x

@[rust_fun "std::f32::{f32}::acosh" -canFail]
def std.f32.F32.acosh (x : F32) : F32 :=
  Libm.acosh x

@[rust_fun "std::f32::{f32}::atanh" -canFail]
def std.f32.F32.atanh (x : F32) : F32 :=
  FScalar.atanh x

@[rust_fun "std::f32::{f32}::gamma" -canFail]
def std.f32.F32.gamma (x : F32) : F32 :=
  Libm.tgamma x

@[rust_fun "std::f32::{f32}::erf" -canFail]
def std.f32.F32.erf (x : F32) : F32 :=
  Libm.erf x

@[rust_fun "std::f32::{f32}::erfc" -canFail]
def std.f32.F32.erfc (x : F32) : F32 :=
  Libm.erfc x

@[rust_fun "std::f32::{f32}::powf" -canFail]
def std.f32.F32.powf (x n : F32) : F32 :=
  Libm.powf x n

@[rust_fun "std::f32::{f32}::log" -canFail]
def std.f32.F32.log (x base : F32) : F32 :=
  FScalar.logBase x base

@[rust_fun "std::f32::{f32}::abs_sub" -canFail]
def std.f32.F32.abs_sub (x other : F32) : F32 :=
  Libm.fdim x other

@[rust_fun "std::f32::{f32}::hypot" -canFail]
def std.f32.F32.hypot (x other : F32) : F32 :=
  Libm.hypot x other

@[rust_fun "std::f32::{f32}::atan2" -canFail]
def std.f32.F32.atan2 (x other : F32) : F32 :=
  Libm.atan2 x other

@[rust_fun "std::f32::{f32}::powi" -canFail]
def std.f32.F32.powi (x : F32) (n : I32) : F32 :=
  Libm.powi x n.val

@[rust_fun "std::f32::{f32}::sin_cos" -canFail]
def std.f32.F32.sin_cos (x : F32) : F32 × F32 :=
  FScalar.sinCos x

@[rust_fun "std::f32::{f32}::ln_gamma" -canFail]
def std.f32.F32.ln_gamma (x : F32) : F32 × I32 :=
  let (v, sign) := Libm.lgammaR x
  (v, ⟨BitVec.ofInt 32 sign⟩)

/-! ## `f64` -/

@[rust_fun "std::f64::{f64}::exp" -canFail]
def std.f64.F64.exp (x : F64) : F64 :=
  Libm.exp x

@[rust_fun "std::f64::{f64}::exp2" -canFail]
def std.f64.F64.exp2 (x : F64) : F64 :=
  Libm.exp2 x

@[rust_fun "std::f64::{f64}::ln" -canFail]
def std.f64.F64.ln (x : F64) : F64 :=
  Libm.log x

@[rust_fun "std::f64::{f64}::log2" -canFail]
def std.f64.F64.log2 (x : F64) : F64 :=
  Libm.log2 x

@[rust_fun "std::f64::{f64}::log10" -canFail]
def std.f64.F64.log10 (x : F64) : F64 :=
  Libm.log10 x

@[rust_fun "std::f64::{f64}::cbrt" -canFail]
def std.f64.F64.cbrt (x : F64) : F64 :=
  Libm.cbrt x

@[rust_fun "std::f64::{f64}::sin" -canFail]
def std.f64.F64.sin (x : F64) : F64 :=
  Libm.sin x

@[rust_fun "std::f64::{f64}::cos" -canFail]
def std.f64.F64.cos (x : F64) : F64 :=
  Libm.cos x

@[rust_fun "std::f64::{f64}::tan" -canFail]
def std.f64.F64.tan (x : F64) : F64 :=
  Libm.tan x

@[rust_fun "std::f64::{f64}::asin" -canFail]
def std.f64.F64.asin (x : F64) : F64 :=
  Libm.asin x

@[rust_fun "std::f64::{f64}::acos" -canFail]
def std.f64.F64.acos (x : F64) : F64 :=
  Libm.acos x

@[rust_fun "std::f64::{f64}::atan" -canFail]
def std.f64.F64.atan (x : F64) : F64 :=
  Libm.atan x

@[rust_fun "std::f64::{f64}::exp_m1" -canFail]
def std.f64.F64.exp_m1 (x : F64) : F64 :=
  Libm.expm1 x

@[rust_fun "std::f64::{f64}::ln_1p" -canFail]
def std.f64.F64.ln_1p (x : F64) : F64 :=
  Libm.log1p x

@[rust_fun "std::f64::{f64}::sinh" -canFail]
def std.f64.F64.sinh (x : F64) : F64 :=
  Libm.sinh x

@[rust_fun "std::f64::{f64}::cosh" -canFail]
def std.f64.F64.cosh (x : F64) : F64 :=
  Libm.cosh x

@[rust_fun "std::f64::{f64}::tanh" -canFail]
def std.f64.F64.tanh (x : F64) : F64 :=
  Libm.tanh x

@[rust_fun "std::f64::{f64}::asinh" -canFail]
def std.f64.F64.asinh (x : F64) : F64 :=
  Libm.asinh x

@[rust_fun "std::f64::{f64}::acosh" -canFail]
def std.f64.F64.acosh (x : F64) : F64 :=
  Libm.acosh x

@[rust_fun "std::f64::{f64}::atanh" -canFail]
def std.f64.F64.atanh (x : F64) : F64 :=
  FScalar.atanh x

@[rust_fun "std::f64::{f64}::gamma" -canFail]
def std.f64.F64.gamma (x : F64) : F64 :=
  Libm.tgamma x

@[rust_fun "std::f64::{f64}::erf" -canFail]
def std.f64.F64.erf (x : F64) : F64 :=
  Libm.erf x

@[rust_fun "std::f64::{f64}::erfc" -canFail]
def std.f64.F64.erfc (x : F64) : F64 :=
  Libm.erfc x

@[rust_fun "std::f64::{f64}::powf" -canFail]
def std.f64.F64.powf (x n : F64) : F64 :=
  Libm.powf x n

@[rust_fun "std::f64::{f64}::log" -canFail]
def std.f64.F64.log (x base : F64) : F64 :=
  FScalar.logBase x base

@[rust_fun "std::f64::{f64}::abs_sub" -canFail]
def std.f64.F64.abs_sub (x other : F64) : F64 :=
  Libm.fdim x other

@[rust_fun "std::f64::{f64}::hypot" -canFail]
def std.f64.F64.hypot (x other : F64) : F64 :=
  Libm.hypot x other

@[rust_fun "std::f64::{f64}::atan2" -canFail]
def std.f64.F64.atan2 (x other : F64) : F64 :=
  Libm.atan2 x other

@[rust_fun "std::f64::{f64}::powi" -canFail]
def std.f64.F64.powi (x : F64) (n : I32) : F64 :=
  Libm.powi x n.val

@[rust_fun "std::f64::{f64}::sin_cos" -canFail]
def std.f64.F64.sin_cos (x : F64) : F64 × F64 :=
  FScalar.sinCos x

@[rust_fun "std::f64::{f64}::ln_gamma" -canFail]
def std.f64.F64.ln_gamma (x : F64) : F64 × I32 :=
  let (v, sign) := Libm.lgammaR x
  (v, ⟨BitVec.ofInt 32 sign⟩)

end Aeneas.Std
