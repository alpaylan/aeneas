module
public import Aeneas.Std.Float.Libm.RustLibm.Extracted.Funs
@[expose] public section

/-!
# `Libm.rustLibm`: the `libm` crate as an instance of `Libm`

The fields are the functions of `libm` 0.2.16 extracted by Aeneas (`Extracted/Funs.lean`):
`sinf`/`sin` for `Libm.sin` at f32/f64, and so on. They are total functions of the class, built
from the extracted `Result`-valued functions by one rule (`value`):

- a returned value is the field's value, with a NaN bit pattern turned into the arithmetic
  `nan`, since Rust leaves the bits of a NaN that a libm function returns unspecified
  (DESIGN.md §5.1, §4.2);
- where the extracted call returns no value (it panics, diverges, or observes the bits of an
  arithmetic `nan`, which fails `nondeterministic`), and for the formats and functions the crate
  does not provide or that are not extracted, the field is the **fallback** instance's.

The instance is therefore parametric in the fallback, `Libm.rustLibm (fallback : Libm)`. A claim
proved for `Libm.rustLibm fb` for every `fb` holds for every platform whose libm agrees with the
crate on the calls the claim makes; when the proof evaluates a field, the fallback is never
consulted for those calls.

What the crate does not provide, or what is not extracted (results/LIBM-SUMMARY.md):
- `powi` (Rust lowers it to compiler-builtins' `__powi*f2`, not to libm): always the fallback;
- f16 and f128: always the fallback (the crate's f16/f128 functions are nightly-only and none of
  the transcendental ones exist);
- `asinf` (f32 `asin`) and f64 `cbrt`: not extracted (they use the crate's generic `Float` trait
  directly), so the fallback;
- f64 `pow` and `tgamma` (and `tgammaf`, which calls `tgamma`): not extracted (Charon's control-flow
  reconstruction duplicates their join blocks into a 184 MB LLBC body, which Aeneas cannot
  process; without the duplication Aeneas rejects the breaks to outer loops), so the fallback.
-/

namespace Aeneas.Std
namespace RustLibm

open Result

/-- The value a libm call contributes: `norm` of the returned value, or the fallback `fb` when the
call returns none. -/
def value {α : Type} (norm : α → α) (fb : α) (r : Result α) : α :=
  match r.match with
  | .ok a => norm a
  | _ => fb

/-- A NaN bit pattern becomes the arithmetic `nan` (`ofCore` of the value's bits). -/
def normNaN {ty : FScalarTy} (x : FScalar ty) : FScalar ty := FScalar.ofCore x.toCore

/-- A one-argument libm function given at f32 and f64 by `f32` and `f64` (when extracted), and
by the fallback `fb` elsewhere. -/
def unary (f32 : Option (F32 → Result F32)) (f64 : Option (F64 → Result F64))
    (fb : {ty : FScalarTy} → FScalar ty → FScalar ty) {ty : FScalarTy} (x : FScalar ty) :
    FScalar ty :=
  match ty, x, f32, f64 with
  | .F32, x, some f, _ => value normNaN (fb x) (f x)
  | .F64, x, _, some f => value normNaN (fb x) (f x)
  | _, x, _, _ => fb x

/-- A two-argument libm function, as `unary`. -/
def binary (f32 : Option (F32 → F32 → Result F32)) (f64 : Option (F64 → F64 → Result F64))
    (fb : {ty : FScalarTy} → FScalar ty → FScalar ty → FScalar ty) {ty : FScalarTy}
    (x y : FScalar ty) : FScalar ty :=
  match ty, x, y, f32, f64 with
  | .F32, x, y, some f, _ => value normNaN (fb x y) (f x y)
  | .F64, x, y, _, some f => value normNaN (fb x y) (f x y)
  | _, x, y, _, _ => fb x y

/-- `lgamma_r`: the value (NaN bit patterns normalised) and the sign of Γ, as `unary`. -/
def lgammaR (f32 : Option (F32 → Result (F32 × I32))) (f64 : Option (F64 → Result (F64 × I32)))
    (fb : {ty : FScalarTy} → FScalar ty → FScalar ty × Int) {ty : FScalarTy} (x : FScalar ty) :
    FScalar ty × Int :=
  let norm {t : FScalarTy} (p : FScalar t × I32) : FScalar t × Int := (normNaN p.1, p.2.val)
  match ty, x, f32, f64 with
  | .F32, x, some f, _ => match (f x).match with
    | .ok p => norm p
    | _ => fb x
  | .F64, x, _, some f => match (f x).match with
    | .ok p => norm p
    | _ => fb x
  | _, x, _, _ => fb x

end RustLibm

open RustLibm in
/-- The extracted `libm` crate as a `Libm`, with `fallback` where the crate gives no value (see
the module documentation). -/
@[instance_reducible] def Libm.rustLibm (fallback : Libm) : Libm where
  powi := @Libm.powi fallback
  powf := binary (some math.powf.powf) none (@Libm.powf fallback)
  exp := unary (some math.expf.expf) (some math.exp.exp) (@Libm.exp fallback)
  exp2 := unary (some math.exp2f.exp2f) (some math.exp2.exp2) (@Libm.exp2 fallback)
  log := unary (some math.logf.logf) (some math.log.log) (@Libm.log fallback)
  log2 := unary (some math.log2f.log2f) (some math.log2.log2) (@Libm.log2 fallback)
  log10 := unary (some math.log10f.log10f) (some math.log10.log10) (@Libm.log10 fallback)
  sin := unary (some math.sinf.sinf) (some math.sin.sin) (@Libm.sin fallback)
  cos := unary (some math.cosf.cosf) (some math.cos.cos) (@Libm.cos fallback)
  tan := unary (some math.tanf.tanf) (some math.tan.tan) (@Libm.tan fallback)
  asin := unary none (some math.asin.asin) (@Libm.asin fallback)
  acos := unary (some math.acosf.acosf) (some math.acos.acos) (@Libm.acos fallback)
  atan := unary (some math.atanf.atanf) (some math.atan.atan) (@Libm.atan fallback)
  atan2 := binary (some math.atan2f.atan2f) (some math.atan2.atan2) (@Libm.atan2 fallback)
  expm1 := unary (some math.expm1f.expm1f) (some math.expm1.expm1) (@Libm.expm1 fallback)
  log1p := unary (some math.log1pf.log1pf) (some math.log1p.log1p) (@Libm.log1p fallback)
  sinh := unary (some math.sinhf.sinhf) (some math.sinh.sinh) (@Libm.sinh fallback)
  cosh := unary (some math.coshf.coshf) (some math.cosh.cosh) (@Libm.cosh fallback)
  tanh := unary (some math.tanhf.tanhf) (some math.tanh.tanh) (@Libm.tanh fallback)
  asinh := unary (some math.asinhf.asinhf) (some math.asinh.asinh) (@Libm.asinh fallback)
  acosh := unary (some math.acoshf.acoshf) (some math.acosh.acosh) (@Libm.acosh fallback)
  hypot := binary (some math.hypotf.hypotf) (some math.hypot.hypot) (@Libm.hypot fallback)
  cbrt := unary (some math.cbrtf.cbrtf) none (@Libm.cbrt fallback)
  fdim := binary (some fun x y => .ok (Boundary.fdimf x y)) (some fun x y => .ok (Boundary.fdim x y))
    (@Libm.fdim fallback)
  tgamma := unary none none (@Libm.tgamma fallback)
  lgammaR := RustLibm.lgammaR (some math.lgammaf_r.lgammaf_r) (some math.lgamma_r.lgamma_r)
    (@Libm.lgammaR fallback)
  erf := unary (some math.erff.erff) (some math.erf.erf) (@Libm.erf fallback)
  erfc := unary (some math.erff.erfcf) (some math.erf.erfc) (@Libm.erfc fallback)

end Aeneas.Std
