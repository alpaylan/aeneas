module
public import Aeneas.Extract
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Float.Rust
@[expose] public section

/-!
# The constants of `f32` and `f64`

`f64::NAN` is the Rust float layer's `nan` (DESIGN.md §4), the other float constants are bit
patterns, and the integer constants (`RADIX`, `MANTISSA_DIGITS`, …) are Aeneas machine integers
of Rust's types (`u32`, `i32`).
-/

namespace Aeneas.Std

open Result

/-! ## `f32` -/

@[rust_const "core::f32::{f32}::NAN"]
def core.f32.F32.NAN : F32 := FScalar.NAN .F32

@[rust_const "core::f32::{f32}::INFINITY"]
def core.f32.F32.INFINITY : F32 := FScalar.INFINITY .F32

@[rust_const "core::f32::{f32}::NEG_INFINITY"]
def core.f32.F32.NEG_INFINITY : F32 := FScalar.NEG_INFINITY .F32

@[rust_const "core::f32::{f32}::MAX"]
def core.f32.F32.MAX : F32 := FScalar.MAX .F32

@[rust_const "core::f32::{f32}::MIN"]
def core.f32.F32.MIN : F32 := FScalar.MIN .F32

@[rust_const "core::f32::{f32}::MIN_POSITIVE"]
def core.f32.F32.MIN_POSITIVE : F32 := FScalar.MIN_POSITIVE .F32

@[rust_const "core::f32::{f32}::EPSILON"]
def core.f32.F32.EPSILON : F32 := FScalar.EPSILON .F32

@[rust_const "core::f32::{f32}::RADIX"]
def core.f32.F32.RADIX : U32 := UScalar.ofNat (FScalar.RADIX)

@[rust_const "core::f32::{f32}::MANTISSA_DIGITS"]
def core.f32.F32.MANTISSA_DIGITS : U32 := UScalar.ofNat (FScalar.MANTISSA_DIGITS .F32)

@[rust_const "core::f32::{f32}::DIGITS"]
def core.f32.F32.DIGITS : U32 := UScalar.ofNat (FScalar.DIGITS .F32)

@[rust_const "core::f32::{f32}::MIN_EXP"]
def core.f32.F32.MIN_EXP : I32 := IScalar.ofInt (FScalar.MIN_EXP .F32)

@[rust_const "core::f32::{f32}::MAX_EXP"]
def core.f32.F32.MAX_EXP : I32 := IScalar.ofInt (FScalar.MAX_EXP .F32)

@[rust_const "core::f32::{f32}::MIN_10_EXP"]
def core.f32.F32.MIN_10_EXP : I32 := IScalar.ofInt (FScalar.MIN_10_EXP .F32)

@[rust_const "core::f32::{f32}::MAX_10_EXP"]
def core.f32.F32.MAX_10_EXP : I32 := IScalar.ofInt (FScalar.MAX_10_EXP .F32)

@[rust_const "core::f32::consts::PI"]
def core.f32.consts.PI : F32 := FScalar.PI .F32

@[rust_const "core::f32::consts::TAU"]
def core.f32.consts.TAU : F32 := FScalar.TAU .F32

@[rust_const "core::f32::consts::FRAC_PI_2"]
def core.f32.consts.FRAC_PI_2 : F32 := FScalar.FRAC_PI_2 .F32

@[rust_const "core::f32::consts::FRAC_PI_3"]
def core.f32.consts.FRAC_PI_3 : F32 := FScalar.FRAC_PI_3 .F32

@[rust_const "core::f32::consts::FRAC_PI_4"]
def core.f32.consts.FRAC_PI_4 : F32 := FScalar.FRAC_PI_4 .F32

@[rust_const "core::f32::consts::FRAC_PI_6"]
def core.f32.consts.FRAC_PI_6 : F32 := FScalar.FRAC_PI_6 .F32

@[rust_const "core::f32::consts::FRAC_PI_8"]
def core.f32.consts.FRAC_PI_8 : F32 := FScalar.FRAC_PI_8 .F32

@[rust_const "core::f32::consts::FRAC_1_PI"]
def core.f32.consts.FRAC_1_PI : F32 := FScalar.FRAC_1_PI .F32

@[rust_const "core::f32::consts::FRAC_2_PI"]
def core.f32.consts.FRAC_2_PI : F32 := FScalar.FRAC_2_PI .F32

@[rust_const "core::f32::consts::FRAC_2_SQRT_PI"]
def core.f32.consts.FRAC_2_SQRT_PI : F32 := FScalar.FRAC_2_SQRT_PI .F32

@[rust_const "core::f32::consts::SQRT_2"]
def core.f32.consts.SQRT_2 : F32 := FScalar.SQRT_2 .F32

@[rust_const "core::f32::consts::FRAC_1_SQRT_2"]
def core.f32.consts.FRAC_1_SQRT_2 : F32 := FScalar.FRAC_1_SQRT_2 .F32

@[rust_const "core::f32::consts::E"]
def core.f32.consts.E : F32 := FScalar.E .F32

@[rust_const "core::f32::consts::LOG2_E"]
def core.f32.consts.LOG2_E : F32 := FScalar.LOG2_E .F32

@[rust_const "core::f32::consts::LOG2_10"]
def core.f32.consts.LOG2_10 : F32 := FScalar.LOG2_10 .F32

@[rust_const "core::f32::consts::LOG10_E"]
def core.f32.consts.LOG10_E : F32 := FScalar.LOG10_E .F32

@[rust_const "core::f32::consts::LOG10_2"]
def core.f32.consts.LOG10_2 : F32 := FScalar.LOG10_2 .F32

@[rust_const "core::f32::consts::LN_2"]
def core.f32.consts.LN_2 : F32 := FScalar.LN_2 .F32

@[rust_const "core::f32::consts::LN_10"]
def core.f32.consts.LN_10 : F32 := FScalar.LN_10 .F32

/-! ## `f64` -/

@[rust_const "core::f64::{f64}::NAN"]
def core.f64.F64.NAN : F64 := FScalar.NAN .F64

@[rust_const "core::f64::{f64}::INFINITY"]
def core.f64.F64.INFINITY : F64 := FScalar.INFINITY .F64

@[rust_const "core::f64::{f64}::NEG_INFINITY"]
def core.f64.F64.NEG_INFINITY : F64 := FScalar.NEG_INFINITY .F64

@[rust_const "core::f64::{f64}::MAX"]
def core.f64.F64.MAX : F64 := FScalar.MAX .F64

@[rust_const "core::f64::{f64}::MIN"]
def core.f64.F64.MIN : F64 := FScalar.MIN .F64

@[rust_const "core::f64::{f64}::MIN_POSITIVE"]
def core.f64.F64.MIN_POSITIVE : F64 := FScalar.MIN_POSITIVE .F64

@[rust_const "core::f64::{f64}::EPSILON"]
def core.f64.F64.EPSILON : F64 := FScalar.EPSILON .F64

@[rust_const "core::f64::{f64}::RADIX"]
def core.f64.F64.RADIX : U32 := UScalar.ofNat (FScalar.RADIX)

@[rust_const "core::f64::{f64}::MANTISSA_DIGITS"]
def core.f64.F64.MANTISSA_DIGITS : U32 := UScalar.ofNat (FScalar.MANTISSA_DIGITS .F64)

@[rust_const "core::f64::{f64}::DIGITS"]
def core.f64.F64.DIGITS : U32 := UScalar.ofNat (FScalar.DIGITS .F64)

@[rust_const "core::f64::{f64}::MIN_EXP"]
def core.f64.F64.MIN_EXP : I32 := IScalar.ofInt (FScalar.MIN_EXP .F64)

@[rust_const "core::f64::{f64}::MAX_EXP"]
def core.f64.F64.MAX_EXP : I32 := IScalar.ofInt (FScalar.MAX_EXP .F64)

@[rust_const "core::f64::{f64}::MIN_10_EXP"]
def core.f64.F64.MIN_10_EXP : I32 := IScalar.ofInt (FScalar.MIN_10_EXP .F64)

@[rust_const "core::f64::{f64}::MAX_10_EXP"]
def core.f64.F64.MAX_10_EXP : I32 := IScalar.ofInt (FScalar.MAX_10_EXP .F64)

@[rust_const "core::f64::consts::PI"]
def core.f64.consts.PI : F64 := FScalar.PI .F64

@[rust_const "core::f64::consts::TAU"]
def core.f64.consts.TAU : F64 := FScalar.TAU .F64

@[rust_const "core::f64::consts::FRAC_PI_2"]
def core.f64.consts.FRAC_PI_2 : F64 := FScalar.FRAC_PI_2 .F64

@[rust_const "core::f64::consts::FRAC_PI_3"]
def core.f64.consts.FRAC_PI_3 : F64 := FScalar.FRAC_PI_3 .F64

@[rust_const "core::f64::consts::FRAC_PI_4"]
def core.f64.consts.FRAC_PI_4 : F64 := FScalar.FRAC_PI_4 .F64

@[rust_const "core::f64::consts::FRAC_PI_6"]
def core.f64.consts.FRAC_PI_6 : F64 := FScalar.FRAC_PI_6 .F64

@[rust_const "core::f64::consts::FRAC_PI_8"]
def core.f64.consts.FRAC_PI_8 : F64 := FScalar.FRAC_PI_8 .F64

@[rust_const "core::f64::consts::FRAC_1_PI"]
def core.f64.consts.FRAC_1_PI : F64 := FScalar.FRAC_1_PI .F64

@[rust_const "core::f64::consts::FRAC_2_PI"]
def core.f64.consts.FRAC_2_PI : F64 := FScalar.FRAC_2_PI .F64

@[rust_const "core::f64::consts::FRAC_2_SQRT_PI"]
def core.f64.consts.FRAC_2_SQRT_PI : F64 := FScalar.FRAC_2_SQRT_PI .F64

@[rust_const "core::f64::consts::SQRT_2"]
def core.f64.consts.SQRT_2 : F64 := FScalar.SQRT_2 .F64

@[rust_const "core::f64::consts::FRAC_1_SQRT_2"]
def core.f64.consts.FRAC_1_SQRT_2 : F64 := FScalar.FRAC_1_SQRT_2 .F64

@[rust_const "core::f64::consts::E"]
def core.f64.consts.E : F64 := FScalar.E .F64

@[rust_const "core::f64::consts::LOG2_E"]
def core.f64.consts.LOG2_E : F64 := FScalar.LOG2_E .F64

@[rust_const "core::f64::consts::LOG2_10"]
def core.f64.consts.LOG2_10 : F64 := FScalar.LOG2_10 .F64

@[rust_const "core::f64::consts::LOG10_E"]
def core.f64.consts.LOG10_E : F64 := FScalar.LOG10_E .F64

@[rust_const "core::f64::consts::LOG10_2"]
def core.f64.consts.LOG10_2 : F64 := FScalar.LOG10_2 .F64

@[rust_const "core::f64::consts::LN_2"]
def core.f64.consts.LN_2 : F64 := FScalar.LN_2 .F64

@[rust_const "core::f64::consts::LN_10"]
def core.f64.consts.LN_10 : F64 := FScalar.LN_10 .F64

end Aeneas.Std
