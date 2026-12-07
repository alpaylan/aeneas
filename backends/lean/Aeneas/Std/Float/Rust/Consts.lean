module
public import Aeneas.Std.Float.Rust.Ty
@[expose] public section

/-!
# Associated constants (`f32::MAX`, `f32::consts::PI`, …)

- `NAN` is `0.0 / 0.0` in the source, so its bits are not guaranteed: it is the arithmetic NaN.
- The other float constants are given by their bits. Those with a structural definition
  (`INFINITY`, `MAX`, `MIN`, `MIN_POSITIVE`, `EPSILON`) are computed from the format; the
  mathematical constants of `consts` are literals in the source, and appear here as the bits
  rustc gives them (nightly-2026-11-25, every type). The kernel spot-checks of the Rust layer
  compare all of them with Rust.
- The integer constants (`RADIX`, `MANTISSA_DIGITS`, …) are integers.
-/

namespace Aeneas.Std.FScalar

open IEEE

def NAN (ty : FScalarTy) : FScalar ty := .nan
def INFINITY (ty : FScalarTy) : FScalar ty := .bits (IEEEFloat.inf false)
def NEG_INFINITY (ty : FScalarTy) : FScalar ty := .bits (IEEEFloat.inf true)
/-- The largest finite value. -/
def MAX (ty : FScalarTy) : FScalar ty := .bits (IEEEFloat.maxFinite false)
/-- The smallest (most negative) finite value. -/
def MIN (ty : FScalarTy) : FScalar ty := .bits (IEEEFloat.maxFinite true)
/-- The smallest positive normal value. -/
def MIN_POSITIVE (ty : FScalarTy) : FScalar ty := .bits (IEEEFloat.minNormal false)
/-- `2^(-m)`, the difference between `1.0` and the next larger value. -/
def EPSILON (ty : FScalarTy) : FScalar ty := .bits (IEEEFloat.ofFields false (bias ty.e - ty.m).toNat 0)

def RADIX : Nat := 2
def MANTISSA_DIGITS (ty : FScalarTy) : Nat := ty.m + 1
/-- One more than the smallest normal exponent (C's convention). -/
def MIN_EXP (ty : FScalarTy) : Int := emin ty.e + 1
/-- One more than the largest exponent. -/
def MAX_EXP (ty : FScalarTy) : Int := emax ty.e + 1
/-- `⌊(MANTISSA_DIGITS - 1) · log₁₀ 2⌋`. -/
def DIGITS : FScalarTy → Nat
  | .F16 => 3 | .F32 => 6 | .F64 => 15 | .F128 => 33
def MIN_10_EXP : FScalarTy → Int
  | .F16 => -4 | .F32 => -37 | .F64 => -307 | .F128 => -4931
def MAX_10_EXP : FScalarTy → Int
  | .F16 => 4 | .F32 => 38 | .F64 => 308 | .F128 => 4932

/-! ## `consts` -/

/-- `consts::PI`. -/
def PI (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x4248 | .F32 => 0x40490fdb
  | .F64 => 0x400921fb54442d18 | .F128 => 0x4000921fb54442d18469898cc51701b8

/-- `consts::TAU`. -/
def TAU (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x4648 | .F32 => 0x40c90fdb
  | .F64 => 0x401921fb54442d18 | .F128 => 0x4001921fb54442d18469898cc51701b8

/-- `consts::FRAC_PI_2`. -/
def FRAC_PI_2 (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x3e48 | .F32 => 0x3fc90fdb
  | .F64 => 0x3ff921fb54442d18 | .F128 => 0x3fff921fb54442d18469898cc51701b8

/-- `consts::FRAC_PI_3`. -/
def FRAC_PI_3 (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x3c30 | .F32 => 0x3f860a92
  | .F64 => 0x3ff0c152382d7366 | .F128 => 0x3fff0c152382d73658465bb32e0f567b

/-- `consts::FRAC_PI_4`. -/
def FRAC_PI_4 (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x3a48 | .F32 => 0x3f490fdb
  | .F64 => 0x3fe921fb54442d18 | .F128 => 0x3ffe921fb54442d18469898cc51701b8

/-- `consts::FRAC_PI_6`. -/
def FRAC_PI_6 (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x3830 | .F32 => 0x3f060a92
  | .F64 => 0x3fe0c152382d7366 | .F128 => 0x3ffe0c152382d73658465bb32e0f567b

/-- `consts::FRAC_PI_8`. -/
def FRAC_PI_8 (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x3648 | .F32 => 0x3ec90fdb
  | .F64 => 0x3fd921fb54442d18 | .F128 => 0x3ffd921fb54442d18469898cc51701b8

/-- `consts::FRAC_1_PI`. -/
def FRAC_1_PI (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x3518 | .F32 => 0x3ea2f983
  | .F64 => 0x3fd45f306dc9c883 | .F128 => 0x3ffd45f306dc9c882a53f84eafa3ea6a

/-- `consts::FRAC_2_PI`. -/
def FRAC_2_PI (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x3918 | .F32 => 0x3f22f983
  | .F64 => 0x3fe45f306dc9c883 | .F128 => 0x3ffe45f306dc9c882a53f84eafa3ea6a

/-- `consts::FRAC_2_SQRT_PI`. -/
def FRAC_2_SQRT_PI (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x3c83 | .F32 => 0x3f906ebb
  | .F64 => 0x3ff20dd750429b6d | .F128 => 0x3fff20dd750429b6d11ae3a914fed7fe

/-- `consts::SQRT_2`. -/
def SQRT_2 (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x3da8 | .F32 => 0x3fb504f3
  | .F64 => 0x3ff6a09e667f3bcd | .F128 => 0x3fff6a09e667f3bcc908b2fb1366ea95

/-- `consts::FRAC_1_SQRT_2`. -/
def FRAC_1_SQRT_2 (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x39a8 | .F32 => 0x3f3504f3
  | .F64 => 0x3fe6a09e667f3bcd | .F128 => 0x3ffe6a09e667f3bcc908b2fb1366ea95

/-- `consts::E`. -/
def E (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x4170 | .F32 => 0x402df854
  | .F64 => 0x4005bf0a8b145769 | .F128 => 0x40005bf0a8b1457695355fb8ac404e7a

/-- `consts::LOG2_E`. -/
def LOG2_E (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x3dc5 | .F32 => 0x3fb8aa3b
  | .F64 => 0x3ff71547652b82fe | .F128 => 0x3fff71547652b82fe1777d0ffda0d23a

/-- `consts::LOG2_10`. -/
def LOG2_10 (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x42a5 | .F32 => 0x40549a78
  | .F64 => 0x400a934f0979a371 | .F128 => 0x4000a934f0979a3715fc9257edfe9b60

/-- `consts::LOG10_E`. -/
def LOG10_E (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x36f3 | .F32 => 0x3ede5bd9
  | .F64 => 0x3fdbcb7b1526e50e | .F128 => 0x3ffdbcb7b1526e50e32a6ab7555f5a68

/-- `consts::LOG10_2`. -/
def LOG10_2 (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x34d1 | .F32 => 0x3e9a209b
  | .F64 => 0x3fd34413509f79ff | .F128 => 0x3ffd34413509f79fef311f12b35816f9

/-- `consts::LN_2`. -/
def LN_2 (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x398c | .F32 => 0x3f317218
  | .F64 => 0x3fe62e42fefa39ef | .F128 => 0x3ffe62e42fefa39ef35793c7673007e6

/-- `consts::LN_10`. -/
def LN_10 (ty : FScalarTy) : FScalar ty := lit ty <| match ty with
  | .F16 => 0x409b | .F32 => 0x40135d8e
  | .F64 => 0x40026bb1bbb55516 | .F128 => 0x400026bb1bbb5551582dd4adac5705a6
end Aeneas.Std.FScalar
