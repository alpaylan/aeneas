module
public import Aeneas.Extract
public import Aeneas.Data.Discriminant
public import Aeneas.Std.Scalar.CoreConvertNum
public import Aeneas.Std.Float.Rust
public import Aeneas.Std.Float.Rust.Result
public import Aeneas.Std.Float.Glue.Traits
@[expose] public section

/-!
# The inherent methods of `f32` and `f64`

One definition per Rust method, named as Aeneas names it (`core::f64::{f64}::abs` is
`core.f64.F64.abs`). Each one delegates to the Rust float layer (`Float/Rust/*.lean`):
- methods that cannot fail are pure, and registered with `-canFail`;
- the model returns an `Outcome` for the operations where Rust leaves a choice (`min`, `max`,
  `copysign`, `to_bits`, …: DESIGN.md §4) or can panic (`clamp`); they are exposed through
  `Outcome.toResult`, so a choice the model does not resolve is `fail nondeterministic`;
- the byte conversions are Rust's own definitions: `to_le_bytes` is
  `self.to_bits().to_le_bytes()` and `from_le_bytes` is `Self::from_bits(u64::from_le_bytes(…))`.
  The `ne` variants are the `le` ones: like the Rust float layer, the glue assumes a
  little-endian target.

`core::num::FpCategory` is the Rust float layer's `FpCategory`; its discriminant is the `isize`
that Rust reads for `classify() as u8`.

The transcendental methods, which need `[Libm]`, are in `Glue/Libm.lean`.
-/

namespace Aeneas.Std

open Result

attribute [rust_type "core::num::FpCategory"] FpCategory
attribute [discriminant isize] FpCategory

/-! ## `f32` -/

/-! ### Pure methods -/

@[rust_fun "core::f32::{f32}::abs" -canFail]
def core.f32.F32.abs (x : F32) : F32 :=
  FScalar.abs x

@[rust_fun "core::f32::{f32}::signum" -canFail]
def core.f32.F32.signum (x : F32) : F32 :=
  FScalar.signum x

@[rust_fun "core::f32::{f32}::recip" -canFail]
def core.f32.F32.recip (x : F32) : F32 :=
  FScalar.recip x

@[rust_fun "core::f32::{f32}::to_degrees" -canFail]
def core.f32.F32.to_degrees (x : F32) : F32 :=
  FScalar.toDegrees x

@[rust_fun "core::f32::{f32}::to_radians" -canFail]
def core.f32.F32.to_radians (x : F32) : F32 :=
  FScalar.toRadians x

@[rust_fun "core::f32::{f32}::next_up" -canFail]
def core.f32.F32.next_up (x : F32) : F32 :=
  FScalar.nextUp x

@[rust_fun "core::f32::{f32}::next_down" -canFail]
def core.f32.F32.next_down (x : F32) : F32 :=
  FScalar.nextDown x

@[rust_fun "core::f32::{f32}::is_nan" -canFail]
def core.f32.F32.is_nan (x : F32) : Bool :=
  FScalar.isNan x

@[rust_fun "core::f32::{f32}::is_infinite" -canFail]
def core.f32.F32.is_infinite (x : F32) : Bool :=
  FScalar.isInfinite x

@[rust_fun "core::f32::{f32}::is_finite" -canFail]
def core.f32.F32.is_finite (x : F32) : Bool :=
  FScalar.isFinite x

@[rust_fun "core::f32::{f32}::is_subnormal" -canFail]
def core.f32.F32.is_subnormal (x : F32) : Bool :=
  FScalar.isSubnormal x

@[rust_fun "core::f32::{f32}::is_normal" -canFail]
def core.f32.F32.is_normal (x : F32) : Bool :=
  FScalar.isNormal x

@[rust_fun "core::f32::{f32}::classify" -canFail]
def core.f32.F32.classify (x : F32) : FpCategory :=
  FScalar.classify x

@[rust_fun "core::f32::{f32}::midpoint" -canFail]
def core.f32.F32.midpoint (x other : F32) : F32 :=
  FScalar.midpoint x other

@[rust_fun "core::f32::{f32}::maximum" -canFail]
def core.f32.F32.maximum (x other : F32) : F32 :=
  FScalar.maximum x other

@[rust_fun "core::f32::{f32}::minimum" -canFail]
def core.f32.F32.minimum (x other : F32) : F32 :=
  FScalar.minimum x other

@[rust_fun "core::f32::{f32}::from_bits" -canFail]
def core.f32.F32.from_bits (v : U32) : F32 :=
  FScalar.fromBits .F32 v.val

@[rust_fun "core::f32::{f32}::from_le_bytes" -canFail]
def core.f32.F32.from_le_bytes (bytes : Array U8 4#usize) : F32 :=
  core.f32.F32.from_bits (core.num.U32.from_le_bytes bytes)

@[rust_fun "core::f32::{f32}::from_be_bytes" -canFail]
def core.f32.F32.from_be_bytes (bytes : Array U8 4#usize) : F32 :=
  core.f32.F32.from_bits (core.num.U32.from_be_bytes bytes)

@[rust_fun "core::f32::{f32}::from_ne_bytes" -canFail]
def core.f32.F32.from_ne_bytes (bytes : Array U8 4#usize) : F32 :=
  core.f32.F32.from_le_bytes bytes

@[rust_fun "std::f32::{f32}::floor" -canFail]
def std.f32.F32.floor (x : F32) : F32 :=
  FScalar.floor x

@[rust_fun "std::f32::{f32}::ceil" -canFail]
def std.f32.F32.ceil (x : F32) : F32 :=
  FScalar.ceil x

@[rust_fun "std::f32::{f32}::round" -canFail]
def std.f32.F32.round (x : F32) : F32 :=
  FScalar.round x

@[rust_fun "std::f32::{f32}::round_ties_even" -canFail]
def std.f32.F32.round_ties_even (x : F32) : F32 :=
  FScalar.roundTiesEven x

@[rust_fun "std::f32::{f32}::trunc" -canFail]
def std.f32.F32.trunc (x : F32) : F32 :=
  FScalar.trunc x

@[rust_fun "std::f32::{f32}::fract" -canFail]
def std.f32.F32.fract (x : F32) : F32 :=
  FScalar.fract x

@[rust_fun "std::f32::{f32}::sqrt" -canFail]
def std.f32.F32.sqrt (x : F32) : F32 :=
  FScalar.sqrt x

@[rust_fun "std::f32::{f32}::mul_add" -canFail]
def std.f32.F32.mul_add (x a b : F32) : F32 :=
  FScalar.mulAdd x a b

@[rust_fun "std::f32::{f32}::div_euclid" -canFail]
def std.f32.F32.div_euclid (x rhs : F32) : F32 :=
  FScalar.divEuclid x rhs

@[rust_fun "std::f32::{f32}::rem_euclid" -canFail]
def std.f32.F32.rem_euclid (x rhs : F32) : F32 :=
  FScalar.remEuclid x rhs

/-! ### Methods where Rust leaves a choice or may panic -/

@[rust_fun "core::f32::{f32}::copysign"]
def core.f32.F32.copysign (x sign : F32) : Result F32 :=
  (FScalar.copysign x sign).toResult

@[rust_fun "core::f32::{f32}::min"]
def core.f32.F32.min (x other : F32) : Result F32 :=
  (FScalar.min x other).toResult

@[rust_fun "core::f32::{f32}::max"]
def core.f32.F32.max (x other : F32) : Result F32 :=
  (FScalar.max x other).toResult

@[rust_fun "core::f32::{f32}::clamp"]
def core.f32.F32.clamp (x min max : F32) : Result F32 :=
  (FScalar.clamp x min max).toResult

@[rust_fun "core::f32::{f32}::to_bits"]
def core.f32.F32.to_bits (x : F32) : Result U32 := do
  let n ← (FScalar.toBits x).toResult
  ok ⟨BitVec.ofNat 32 n⟩

@[rust_fun "core::f32::{f32}::to_le_bytes"]
def core.f32.F32.to_le_bytes (x : F32) : Result (Array U8 4#usize) := do
  let bits ← core.f32.F32.to_bits x
  ok (core.num.U32.to_le_bytes bits)

@[rust_fun "core::f32::{f32}::to_be_bytes"]
def core.f32.F32.to_be_bytes (x : F32) : Result (Array U8 4#usize) := do
  let bits ← core.f32.F32.to_bits x
  ok (core.num.U32.to_be_bytes bits)

@[rust_fun "core::f32::{f32}::to_ne_bytes"]
def core.f32.F32.to_ne_bytes (x : F32) : Result (Array U8 4#usize) :=
  core.f32.F32.to_le_bytes x

@[rust_fun "core::f32::{f32}::is_sign_positive"]
def core.f32.F32.is_sign_positive (x : F32) : Result Bool :=
  (FScalar.isSignPositive x).toResult

@[rust_fun "core::f32::{f32}::is_sign_negative"]
def core.f32.F32.is_sign_negative (x : F32) : Result Bool :=
  (FScalar.isSignNegative x).toResult

@[rust_fun "core::f32::{f32}::total_cmp"]
def core.f32.F32.total_cmp (x other : F32) : Result Ordering :=
  (FScalar.totalCmp x other).toResult

@[rust_fun "core::f32::{f32}::to_int_unchecked"]
def core.f32.F32.to_int_unchecked {Int : Type} (inst : core.convert.num.FloatToInt F32 Int) (x : F32) : Result Int :=
  inst.to_int_unchecked x

/-! ## `f64` -/

/-! ### Pure methods -/

@[rust_fun "core::f64::{f64}::abs" -canFail]
def core.f64.F64.abs (x : F64) : F64 :=
  FScalar.abs x

@[rust_fun "core::f64::{f64}::signum" -canFail]
def core.f64.F64.signum (x : F64) : F64 :=
  FScalar.signum x

@[rust_fun "core::f64::{f64}::recip" -canFail]
def core.f64.F64.recip (x : F64) : F64 :=
  FScalar.recip x

@[rust_fun "core::f64::{f64}::to_degrees" -canFail]
def core.f64.F64.to_degrees (x : F64) : F64 :=
  FScalar.toDegrees x

@[rust_fun "core::f64::{f64}::to_radians" -canFail]
def core.f64.F64.to_radians (x : F64) : F64 :=
  FScalar.toRadians x

@[rust_fun "core::f64::{f64}::next_up" -canFail]
def core.f64.F64.next_up (x : F64) : F64 :=
  FScalar.nextUp x

@[rust_fun "core::f64::{f64}::next_down" -canFail]
def core.f64.F64.next_down (x : F64) : F64 :=
  FScalar.nextDown x

@[rust_fun "core::f64::{f64}::is_nan" -canFail]
def core.f64.F64.is_nan (x : F64) : Bool :=
  FScalar.isNan x

@[rust_fun "core::f64::{f64}::is_infinite" -canFail]
def core.f64.F64.is_infinite (x : F64) : Bool :=
  FScalar.isInfinite x

@[rust_fun "core::f64::{f64}::is_finite" -canFail]
def core.f64.F64.is_finite (x : F64) : Bool :=
  FScalar.isFinite x

@[rust_fun "core::f64::{f64}::is_subnormal" -canFail]
def core.f64.F64.is_subnormal (x : F64) : Bool :=
  FScalar.isSubnormal x

@[rust_fun "core::f64::{f64}::is_normal" -canFail]
def core.f64.F64.is_normal (x : F64) : Bool :=
  FScalar.isNormal x

@[rust_fun "core::f64::{f64}::classify" -canFail]
def core.f64.F64.classify (x : F64) : FpCategory :=
  FScalar.classify x

@[rust_fun "core::f64::{f64}::midpoint" -canFail]
def core.f64.F64.midpoint (x other : F64) : F64 :=
  FScalar.midpoint x other

@[rust_fun "core::f64::{f64}::maximum" -canFail]
def core.f64.F64.maximum (x other : F64) : F64 :=
  FScalar.maximum x other

@[rust_fun "core::f64::{f64}::minimum" -canFail]
def core.f64.F64.minimum (x other : F64) : F64 :=
  FScalar.minimum x other

@[rust_fun "core::f64::{f64}::from_bits" -canFail]
def core.f64.F64.from_bits (v : U64) : F64 :=
  FScalar.fromBits .F64 v.val

@[rust_fun "core::f64::{f64}::from_le_bytes" -canFail]
def core.f64.F64.from_le_bytes (bytes : Array U8 8#usize) : F64 :=
  core.f64.F64.from_bits (core.num.U64.from_le_bytes bytes)

@[rust_fun "core::f64::{f64}::from_be_bytes" -canFail]
def core.f64.F64.from_be_bytes (bytes : Array U8 8#usize) : F64 :=
  core.f64.F64.from_bits (core.num.U64.from_be_bytes bytes)

@[rust_fun "core::f64::{f64}::from_ne_bytes" -canFail]
def core.f64.F64.from_ne_bytes (bytes : Array U8 8#usize) : F64 :=
  core.f64.F64.from_le_bytes bytes

@[rust_fun "std::f64::{f64}::floor" -canFail]
def std.f64.F64.floor (x : F64) : F64 :=
  FScalar.floor x

@[rust_fun "std::f64::{f64}::ceil" -canFail]
def std.f64.F64.ceil (x : F64) : F64 :=
  FScalar.ceil x

@[rust_fun "std::f64::{f64}::round" -canFail]
def std.f64.F64.round (x : F64) : F64 :=
  FScalar.round x

@[rust_fun "std::f64::{f64}::round_ties_even" -canFail]
def std.f64.F64.round_ties_even (x : F64) : F64 :=
  FScalar.roundTiesEven x

@[rust_fun "std::f64::{f64}::trunc" -canFail]
def std.f64.F64.trunc (x : F64) : F64 :=
  FScalar.trunc x

@[rust_fun "std::f64::{f64}::fract" -canFail]
def std.f64.F64.fract (x : F64) : F64 :=
  FScalar.fract x

@[rust_fun "std::f64::{f64}::sqrt" -canFail]
def std.f64.F64.sqrt (x : F64) : F64 :=
  FScalar.sqrt x

@[rust_fun "std::f64::{f64}::mul_add" -canFail]
def std.f64.F64.mul_add (x a b : F64) : F64 :=
  FScalar.mulAdd x a b

@[rust_fun "std::f64::{f64}::div_euclid" -canFail]
def std.f64.F64.div_euclid (x rhs : F64) : F64 :=
  FScalar.divEuclid x rhs

@[rust_fun "std::f64::{f64}::rem_euclid" -canFail]
def std.f64.F64.rem_euclid (x rhs : F64) : F64 :=
  FScalar.remEuclid x rhs

/-! ### Methods where Rust leaves a choice or may panic -/

@[rust_fun "core::f64::{f64}::copysign"]
def core.f64.F64.copysign (x sign : F64) : Result F64 :=
  (FScalar.copysign x sign).toResult

@[rust_fun "core::f64::{f64}::min"]
def core.f64.F64.min (x other : F64) : Result F64 :=
  (FScalar.min x other).toResult

@[rust_fun "core::f64::{f64}::max"]
def core.f64.F64.max (x other : F64) : Result F64 :=
  (FScalar.max x other).toResult

@[rust_fun "core::f64::{f64}::clamp"]
def core.f64.F64.clamp (x min max : F64) : Result F64 :=
  (FScalar.clamp x min max).toResult

@[rust_fun "core::f64::{f64}::to_bits"]
def core.f64.F64.to_bits (x : F64) : Result U64 := do
  let n ← (FScalar.toBits x).toResult
  ok ⟨BitVec.ofNat 64 n⟩

@[rust_fun "core::f64::{f64}::to_le_bytes"]
def core.f64.F64.to_le_bytes (x : F64) : Result (Array U8 8#usize) := do
  let bits ← core.f64.F64.to_bits x
  ok (core.num.U64.to_le_bytes bits)

@[rust_fun "core::f64::{f64}::to_be_bytes"]
def core.f64.F64.to_be_bytes (x : F64) : Result (Array U8 8#usize) := do
  let bits ← core.f64.F64.to_bits x
  ok (core.num.U64.to_be_bytes bits)

@[rust_fun "core::f64::{f64}::to_ne_bytes"]
def core.f64.F64.to_ne_bytes (x : F64) : Result (Array U8 8#usize) :=
  core.f64.F64.to_le_bytes x

@[rust_fun "core::f64::{f64}::is_sign_positive"]
def core.f64.F64.is_sign_positive (x : F64) : Result Bool :=
  (FScalar.isSignPositive x).toResult

@[rust_fun "core::f64::{f64}::is_sign_negative"]
def core.f64.F64.is_sign_negative (x : F64) : Result Bool :=
  (FScalar.isSignNegative x).toResult

@[rust_fun "core::f64::{f64}::total_cmp"]
def core.f64.F64.total_cmp (x other : F64) : Result Ordering :=
  (FScalar.totalCmp x other).toResult

@[rust_fun "core::f64::{f64}::to_int_unchecked"]
def core.f64.F64.to_int_unchecked {Int : Type} (inst : core.convert.num.FloatToInt F64 Int) (x : F64) : Result Int :=
  inst.to_int_unchecked x

end Aeneas.Std
