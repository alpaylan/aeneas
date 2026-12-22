module
public import Aeneas.Extract
public import Aeneas.Std.Core.Core
public import Aeneas.Std.Core.Cmp
public import Aeneas.Std.Core.Default
public import Aeneas.Std.Core.Marker
public import Aeneas.Std.Float.Rust
public import Aeneas.Std.Float.Glue.Casts
@[expose] public section

/-!
# The trait implementations of `f32` and `f64`

- `Clone`, `Copy`, `Sized`, `PartialEq`, `PartialOrd`, `Default` (`+0.0`) and the lossless `From`
  conversions: the methods and the implementations, named as Aeneas names them
  (`F64.Insts.CoreCmpPartialEqF64`). There is no `Eq`, `Ord` or `Hash` for floats in Rust.
- `Add`, `Sub`, `Mul`, `Div`, `Rem`, `Neg` and the `*Assign` traits, with the by-reference forms
  of `forward_ref_binop!`/`forward_ref_unop!`/`forward_ref_op_assign!`: the methods only. The
  traits themselves are not part of Aeneas's library, so the implementations are generated in
  the crate's files and refer to these methods.
- `core::convert::num::FloatToInt`, the sealed trait behind `to_int_unchecked`: the trait, and
  its methods and implementations for every integer type, over `Glue/Casts.lean`.

Every trait method returns `Result`, as Aeneas's trait structures require.
-/

namespace Aeneas.Std

open Result

@[rust_trait "core::convert::num::FloatToInt"]
structure core.convert.num.FloatToInt (Self : Type _) (Int : Type _) where
  to_int_unchecked : Self → Result Int
  to_int_saturating : Self → Result Int
  to_int_checked : Self → Result (Option Int)

/-! ## `f32` -/

@[rust_fun "core::clone::impls::{core::clone::Clone<f32>}::clone"]
def F32.Insts.CoreCloneClone.clone (x : F32) : Result F32 :=
  ok x

@[reducible, rust_trait_impl "core::clone::Clone<f32>"]
def F32.Insts.CoreCloneClone : core.clone.Clone F32 := {
  clone := F32.Insts.CoreCloneClone.clone
}

@[reducible, rust_trait_impl "core::marker::Copy<f32>"]
def F32.Insts.CoreMarkerCopy : core.marker.Copy F32 := {
  cloneInst := F32.Insts.CoreCloneClone
}

@[reducible, rust_trait_impl "core::marker::Sized<f32>"]
def F32.Insts.CoreMarkerSized : core.marker.Sized F32 := {
  SIZE := 4#usize
}

@[rust_fun "core::cmp::impls::{core::cmp::PartialEq<f32, f32>}::eq"]
def F32.Insts.CoreCmpPartialEqF32.eq (x other : F32) : Result Bool :=
  ok (FScalar.eq x other)

@[rust_fun "core::cmp::impls::{core::cmp::PartialEq<f32, f32>}::ne"]
def F32.Insts.CoreCmpPartialEqF32.ne (x other : F32) : Result Bool :=
  ok (FScalar.ne x other)

@[reducible, rust_trait_impl "core::cmp::PartialEq<f32, f32>"]
def F32.Insts.CoreCmpPartialEqF32 : core.cmp.PartialEq F32 F32 := {
  eq := F32.Insts.CoreCmpPartialEqF32.eq
  ne := F32.Insts.CoreCmpPartialEqF32.ne
}

@[rust_fun "core::cmp::impls::{core::cmp::PartialOrd<f32, f32>}::partial_cmp"]
def F32.Insts.CoreCmpPartialOrdF32.partial_cmp (x other : F32) : Result (Option Ordering) :=
  ok (FScalar.partialCmp x other)

@[rust_fun "core::cmp::impls::{core::cmp::PartialOrd<f32, f32>}::lt"]
def F32.Insts.CoreCmpPartialOrdF32.lt (x other : F32) : Result Bool :=
  ok (FScalar.lt x other)

@[rust_fun "core::cmp::impls::{core::cmp::PartialOrd<f32, f32>}::le"]
def F32.Insts.CoreCmpPartialOrdF32.le (x other : F32) : Result Bool :=
  ok (FScalar.le x other)

@[rust_fun "core::cmp::impls::{core::cmp::PartialOrd<f32, f32>}::gt"]
def F32.Insts.CoreCmpPartialOrdF32.gt (x other : F32) : Result Bool :=
  ok (FScalar.gt x other)

@[rust_fun "core::cmp::impls::{core::cmp::PartialOrd<f32, f32>}::ge"]
def F32.Insts.CoreCmpPartialOrdF32.ge (x other : F32) : Result Bool :=
  ok (FScalar.ge x other)

@[reducible, rust_trait_impl "core::cmp::PartialOrd<f32, f32>"]
def F32.Insts.CoreCmpPartialOrdF32 : core.cmp.PartialOrd F32 F32 := {
  partialEqInst := F32.Insts.CoreCmpPartialEqF32
  partial_cmp := F32.Insts.CoreCmpPartialOrdF32.partial_cmp
  lt := F32.Insts.CoreCmpPartialOrdF32.lt
  le := F32.Insts.CoreCmpPartialOrdF32.le
  gt := F32.Insts.CoreCmpPartialOrdF32.gt
  ge := F32.Insts.CoreCmpPartialOrdF32.ge
}

@[rust_fun "core::default::{core::default::Default<f32>}::default"]
def F32.Insts.CoreDefaultDefault.default : Result F32 :=
  ok (FScalar.zero .F32)

@[reducible, rust_trait_impl "core::default::Default<f32>"]
def F32.Insts.CoreDefaultDefault : core.default.Default F32 := {
  default := F32.Insts.CoreDefaultDefault.default
}

@[rust_fun "core::convert::num::{core::convert::From<f32, bool>}::from"]
def F32.Insts.CoreConvertFromBool.from (x : Bool) : Result F32 :=
  ok (FScalar.ofInt .F32 (if x then 1 else 0))

@[reducible, rust_trait_impl "core::convert::From<f32, bool>"]
def F32.Insts.CoreConvertFromBool : core.convert.From F32 Bool := {
  «from» := F32.Insts.CoreConvertFromBool.from
}

@[rust_fun "core::convert::num::{core::convert::From<f32, i8>}::from"]
def F32.Insts.CoreConvertFromI8.from (x : I8) : Result F32 :=
  ok (FScalar.ofIScalar .F32 x)

@[reducible, rust_trait_impl "core::convert::From<f32, i8>"]
def F32.Insts.CoreConvertFromI8 : core.convert.From F32 I8 := {
  «from» := F32.Insts.CoreConvertFromI8.from
}

@[rust_fun "core::convert::num::{core::convert::From<f32, i16>}::from"]
def F32.Insts.CoreConvertFromI16.from (x : I16) : Result F32 :=
  ok (FScalar.ofIScalar .F32 x)

@[reducible, rust_trait_impl "core::convert::From<f32, i16>"]
def F32.Insts.CoreConvertFromI16 : core.convert.From F32 I16 := {
  «from» := F32.Insts.CoreConvertFromI16.from
}

@[rust_fun "core::convert::num::{core::convert::From<f32, u8>}::from"]
def F32.Insts.CoreConvertFromU8.from (x : U8) : Result F32 :=
  ok (FScalar.ofUScalar .F32 x)

@[reducible, rust_trait_impl "core::convert::From<f32, u8>"]
def F32.Insts.CoreConvertFromU8 : core.convert.From F32 U8 := {
  «from» := F32.Insts.CoreConvertFromU8.from
}

@[rust_fun "core::convert::num::{core::convert::From<f32, u16>}::from"]
def F32.Insts.CoreConvertFromU16.from (x : U16) : Result F32 :=
  ok (FScalar.ofUScalar .F32 x)

@[reducible, rust_trait_impl "core::convert::From<f32, u16>"]
def F32.Insts.CoreConvertFromU16 : core.convert.From F32 U16 := {
  «from» := F32.Insts.CoreConvertFromU16.from
}

@[rust_fun "core::ops::arith::{core::ops::arith::Add<f32, f32, f32>}::add"]
def F32.Insts.CoreOpsArithAddF32F32.add (x other : F32) : Result F32 :=
  ok (FScalar.add x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Add<f32, &'0 f32, f32>}::add"]
def F32.Insts.CoreOpsArithAddShared0F32F32.add (x other : F32) : Result F32 :=
  ok (FScalar.add x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Add<&'0 f32, f32, f32>}::add"]
def Shared0F32.Insts.CoreOpsArithAddF32F32.add (x other : F32) : Result F32 :=
  ok (FScalar.add x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Add<&'1 f32, &'0 f32, f32>}::add"]
def Shared1F32.Insts.CoreOpsArithAddShared0F32F32.add (x other : F32) : Result F32 :=
  ok (FScalar.add x other)

@[rust_fun "core::ops::arith::{core::ops::arith::AddAssign<f32, f32>}::add_assign"]
def F32.Insts.CoreOpsArithAddAssignF32.add_assign (x other : F32) : Result F32 :=
  ok (FScalar.add x other)

@[rust_fun "core::ops::arith::{core::ops::arith::AddAssign<f32, &'0 f32>}::add_assign"]
def F32.Insts.CoreOpsArithAddAssignShared0F32.add_assign (x other : F32) : Result F32 :=
  ok (FScalar.add x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Sub<f32, f32, f32>}::sub"]
def F32.Insts.CoreOpsArithSubF32F32.sub (x other : F32) : Result F32 :=
  ok (FScalar.sub x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Sub<f32, &'0 f32, f32>}::sub"]
def F32.Insts.CoreOpsArithSubShared0F32F32.sub (x other : F32) : Result F32 :=
  ok (FScalar.sub x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Sub<&'0 f32, f32, f32>}::sub"]
def Shared0F32.Insts.CoreOpsArithSubF32F32.sub (x other : F32) : Result F32 :=
  ok (FScalar.sub x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Sub<&'1 f32, &'0 f32, f32>}::sub"]
def Shared1F32.Insts.CoreOpsArithSubShared0F32F32.sub (x other : F32) : Result F32 :=
  ok (FScalar.sub x other)

@[rust_fun "core::ops::arith::{core::ops::arith::SubAssign<f32, f32>}::sub_assign"]
def F32.Insts.CoreOpsArithSubAssignF32.sub_assign (x other : F32) : Result F32 :=
  ok (FScalar.sub x other)

@[rust_fun "core::ops::arith::{core::ops::arith::SubAssign<f32, &'0 f32>}::sub_assign"]
def F32.Insts.CoreOpsArithSubAssignShared0F32.sub_assign (x other : F32) : Result F32 :=
  ok (FScalar.sub x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Mul<f32, f32, f32>}::mul"]
def F32.Insts.CoreOpsArithMulF32F32.mul (x other : F32) : Result F32 :=
  ok (FScalar.mul x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Mul<f32, &'0 f32, f32>}::mul"]
def F32.Insts.CoreOpsArithMulShared0F32F32.mul (x other : F32) : Result F32 :=
  ok (FScalar.mul x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Mul<&'0 f32, f32, f32>}::mul"]
def Shared0F32.Insts.CoreOpsArithMulF32F32.mul (x other : F32) : Result F32 :=
  ok (FScalar.mul x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Mul<&'1 f32, &'0 f32, f32>}::mul"]
def Shared1F32.Insts.CoreOpsArithMulShared0F32F32.mul (x other : F32) : Result F32 :=
  ok (FScalar.mul x other)

@[rust_fun "core::ops::arith::{core::ops::arith::MulAssign<f32, f32>}::mul_assign"]
def F32.Insts.CoreOpsArithMulAssignF32.mul_assign (x other : F32) : Result F32 :=
  ok (FScalar.mul x other)

@[rust_fun "core::ops::arith::{core::ops::arith::MulAssign<f32, &'0 f32>}::mul_assign"]
def F32.Insts.CoreOpsArithMulAssignShared0F32.mul_assign (x other : F32) : Result F32 :=
  ok (FScalar.mul x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Div<f32, f32, f32>}::div"]
def F32.Insts.CoreOpsArithDivF32F32.div (x other : F32) : Result F32 :=
  ok (FScalar.div x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Div<f32, &'0 f32, f32>}::div"]
def F32.Insts.CoreOpsArithDivShared0F32F32.div (x other : F32) : Result F32 :=
  ok (FScalar.div x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Div<&'0 f32, f32, f32>}::div"]
def Shared0F32.Insts.CoreOpsArithDivF32F32.div (x other : F32) : Result F32 :=
  ok (FScalar.div x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Div<&'1 f32, &'0 f32, f32>}::div"]
def Shared1F32.Insts.CoreOpsArithDivShared0F32F32.div (x other : F32) : Result F32 :=
  ok (FScalar.div x other)

@[rust_fun "core::ops::arith::{core::ops::arith::DivAssign<f32, f32>}::div_assign"]
def F32.Insts.CoreOpsArithDivAssignF32.div_assign (x other : F32) : Result F32 :=
  ok (FScalar.div x other)

@[rust_fun "core::ops::arith::{core::ops::arith::DivAssign<f32, &'0 f32>}::div_assign"]
def F32.Insts.CoreOpsArithDivAssignShared0F32.div_assign (x other : F32) : Result F32 :=
  ok (FScalar.div x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Rem<f32, f32, f32>}::rem"]
def F32.Insts.CoreOpsArithRemF32F32.rem (x other : F32) : Result F32 :=
  ok (FScalar.rem x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Rem<f32, &'0 f32, f32>}::rem"]
def F32.Insts.CoreOpsArithRemShared0F32F32.rem (x other : F32) : Result F32 :=
  ok (FScalar.rem x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Rem<&'0 f32, f32, f32>}::rem"]
def Shared0F32.Insts.CoreOpsArithRemF32F32.rem (x other : F32) : Result F32 :=
  ok (FScalar.rem x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Rem<&'1 f32, &'0 f32, f32>}::rem"]
def Shared1F32.Insts.CoreOpsArithRemShared0F32F32.rem (x other : F32) : Result F32 :=
  ok (FScalar.rem x other)

@[rust_fun "core::ops::arith::{core::ops::arith::RemAssign<f32, f32>}::rem_assign"]
def F32.Insts.CoreOpsArithRemAssignF32.rem_assign (x other : F32) : Result F32 :=
  ok (FScalar.rem x other)

@[rust_fun "core::ops::arith::{core::ops::arith::RemAssign<f32, &'0 f32>}::rem_assign"]
def F32.Insts.CoreOpsArithRemAssignShared0F32.rem_assign (x other : F32) : Result F32 :=
  ok (FScalar.rem x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Neg<f32, f32>}::neg"]
def F32.Insts.CoreOpsArithNegF32.neg (x : F32) : Result F32 :=
  ok (FScalar.neg x)

@[rust_fun "core::ops::arith::{core::ops::arith::Neg<&'0 f32, f32>}::neg"]
def Shared0F32.Insts.CoreOpsArithNegF32.neg (x : F32) : Result F32 :=
  ok (FScalar.neg x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u8>}::to_int_unchecked"]
def F32.Insts.CoreConvertNumFloatToIntU8.to_int_unchecked (x : F32) : Result U8 :=
  FScalar.toUScalarUnchecked .U8 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u8>}::to_int_saturating"]
def F32.Insts.CoreConvertNumFloatToIntU8.to_int_saturating (x : F32) : Result U8 :=
  ok (FScalar.toUScalarSat .U8 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u8>}::to_int_checked"]
def F32.Insts.CoreConvertNumFloatToIntU8.to_int_checked (x : F32) : Result (Option U8) :=
  ok (FScalar.toUScalarChecked .U8 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f32, u8>"]
def F32.Insts.CoreConvertNumFloatToIntU8 : core.convert.num.FloatToInt F32 U8 := {
  to_int_unchecked := F32.Insts.CoreConvertNumFloatToIntU8.to_int_unchecked
  to_int_saturating := F32.Insts.CoreConvertNumFloatToIntU8.to_int_saturating
  to_int_checked := F32.Insts.CoreConvertNumFloatToIntU8.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u16>}::to_int_unchecked"]
def F32.Insts.CoreConvertNumFloatToIntU16.to_int_unchecked (x : F32) : Result U16 :=
  FScalar.toUScalarUnchecked .U16 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u16>}::to_int_saturating"]
def F32.Insts.CoreConvertNumFloatToIntU16.to_int_saturating (x : F32) : Result U16 :=
  ok (FScalar.toUScalarSat .U16 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u16>}::to_int_checked"]
def F32.Insts.CoreConvertNumFloatToIntU16.to_int_checked (x : F32) : Result (Option U16) :=
  ok (FScalar.toUScalarChecked .U16 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f32, u16>"]
def F32.Insts.CoreConvertNumFloatToIntU16 : core.convert.num.FloatToInt F32 U16 := {
  to_int_unchecked := F32.Insts.CoreConvertNumFloatToIntU16.to_int_unchecked
  to_int_saturating := F32.Insts.CoreConvertNumFloatToIntU16.to_int_saturating
  to_int_checked := F32.Insts.CoreConvertNumFloatToIntU16.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u32>}::to_int_unchecked"]
def F32.Insts.CoreConvertNumFloatToIntU32.to_int_unchecked (x : F32) : Result U32 :=
  FScalar.toUScalarUnchecked .U32 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u32>}::to_int_saturating"]
def F32.Insts.CoreConvertNumFloatToIntU32.to_int_saturating (x : F32) : Result U32 :=
  ok (FScalar.toUScalarSat .U32 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u32>}::to_int_checked"]
def F32.Insts.CoreConvertNumFloatToIntU32.to_int_checked (x : F32) : Result (Option U32) :=
  ok (FScalar.toUScalarChecked .U32 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f32, u32>"]
def F32.Insts.CoreConvertNumFloatToIntU32 : core.convert.num.FloatToInt F32 U32 := {
  to_int_unchecked := F32.Insts.CoreConvertNumFloatToIntU32.to_int_unchecked
  to_int_saturating := F32.Insts.CoreConvertNumFloatToIntU32.to_int_saturating
  to_int_checked := F32.Insts.CoreConvertNumFloatToIntU32.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u64>}::to_int_unchecked"]
def F32.Insts.CoreConvertNumFloatToIntU64.to_int_unchecked (x : F32) : Result U64 :=
  FScalar.toUScalarUnchecked .U64 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u64>}::to_int_saturating"]
def F32.Insts.CoreConvertNumFloatToIntU64.to_int_saturating (x : F32) : Result U64 :=
  ok (FScalar.toUScalarSat .U64 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u64>}::to_int_checked"]
def F32.Insts.CoreConvertNumFloatToIntU64.to_int_checked (x : F32) : Result (Option U64) :=
  ok (FScalar.toUScalarChecked .U64 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f32, u64>"]
def F32.Insts.CoreConvertNumFloatToIntU64 : core.convert.num.FloatToInt F32 U64 := {
  to_int_unchecked := F32.Insts.CoreConvertNumFloatToIntU64.to_int_unchecked
  to_int_saturating := F32.Insts.CoreConvertNumFloatToIntU64.to_int_saturating
  to_int_checked := F32.Insts.CoreConvertNumFloatToIntU64.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u128>}::to_int_unchecked"]
def F32.Insts.CoreConvertNumFloatToIntU128.to_int_unchecked (x : F32) : Result U128 :=
  FScalar.toUScalarUnchecked .U128 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u128>}::to_int_saturating"]
def F32.Insts.CoreConvertNumFloatToIntU128.to_int_saturating (x : F32) : Result U128 :=
  ok (FScalar.toUScalarSat .U128 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, u128>}::to_int_checked"]
def F32.Insts.CoreConvertNumFloatToIntU128.to_int_checked (x : F32) : Result (Option U128) :=
  ok (FScalar.toUScalarChecked .U128 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f32, u128>"]
def F32.Insts.CoreConvertNumFloatToIntU128 : core.convert.num.FloatToInt F32 U128 := {
  to_int_unchecked := F32.Insts.CoreConvertNumFloatToIntU128.to_int_unchecked
  to_int_saturating := F32.Insts.CoreConvertNumFloatToIntU128.to_int_saturating
  to_int_checked := F32.Insts.CoreConvertNumFloatToIntU128.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, usize>}::to_int_unchecked"]
def F32.Insts.CoreConvertNumFloatToIntUsize.to_int_unchecked (x : F32) : Result Usize :=
  FScalar.toUScalarUnchecked .Usize x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, usize>}::to_int_saturating"]
def F32.Insts.CoreConvertNumFloatToIntUsize.to_int_saturating (x : F32) : Result Usize :=
  ok (FScalar.toUScalarSat .Usize x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, usize>}::to_int_checked"]
def F32.Insts.CoreConvertNumFloatToIntUsize.to_int_checked (x : F32) : Result (Option Usize) :=
  ok (FScalar.toUScalarChecked .Usize x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f32, usize>"]
def F32.Insts.CoreConvertNumFloatToIntUsize : core.convert.num.FloatToInt F32 Usize := {
  to_int_unchecked := F32.Insts.CoreConvertNumFloatToIntUsize.to_int_unchecked
  to_int_saturating := F32.Insts.CoreConvertNumFloatToIntUsize.to_int_saturating
  to_int_checked := F32.Insts.CoreConvertNumFloatToIntUsize.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i8>}::to_int_unchecked"]
def F32.Insts.CoreConvertNumFloatToIntI8.to_int_unchecked (x : F32) : Result I8 :=
  FScalar.toIScalarUnchecked .I8 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i8>}::to_int_saturating"]
def F32.Insts.CoreConvertNumFloatToIntI8.to_int_saturating (x : F32) : Result I8 :=
  ok (FScalar.toIScalarSat .I8 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i8>}::to_int_checked"]
def F32.Insts.CoreConvertNumFloatToIntI8.to_int_checked (x : F32) : Result (Option I8) :=
  ok (FScalar.toIScalarChecked .I8 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f32, i8>"]
def F32.Insts.CoreConvertNumFloatToIntI8 : core.convert.num.FloatToInt F32 I8 := {
  to_int_unchecked := F32.Insts.CoreConvertNumFloatToIntI8.to_int_unchecked
  to_int_saturating := F32.Insts.CoreConvertNumFloatToIntI8.to_int_saturating
  to_int_checked := F32.Insts.CoreConvertNumFloatToIntI8.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i16>}::to_int_unchecked"]
def F32.Insts.CoreConvertNumFloatToIntI16.to_int_unchecked (x : F32) : Result I16 :=
  FScalar.toIScalarUnchecked .I16 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i16>}::to_int_saturating"]
def F32.Insts.CoreConvertNumFloatToIntI16.to_int_saturating (x : F32) : Result I16 :=
  ok (FScalar.toIScalarSat .I16 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i16>}::to_int_checked"]
def F32.Insts.CoreConvertNumFloatToIntI16.to_int_checked (x : F32) : Result (Option I16) :=
  ok (FScalar.toIScalarChecked .I16 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f32, i16>"]
def F32.Insts.CoreConvertNumFloatToIntI16 : core.convert.num.FloatToInt F32 I16 := {
  to_int_unchecked := F32.Insts.CoreConvertNumFloatToIntI16.to_int_unchecked
  to_int_saturating := F32.Insts.CoreConvertNumFloatToIntI16.to_int_saturating
  to_int_checked := F32.Insts.CoreConvertNumFloatToIntI16.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i32>}::to_int_unchecked"]
def F32.Insts.CoreConvertNumFloatToIntI32.to_int_unchecked (x : F32) : Result I32 :=
  FScalar.toIScalarUnchecked .I32 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i32>}::to_int_saturating"]
def F32.Insts.CoreConvertNumFloatToIntI32.to_int_saturating (x : F32) : Result I32 :=
  ok (FScalar.toIScalarSat .I32 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i32>}::to_int_checked"]
def F32.Insts.CoreConvertNumFloatToIntI32.to_int_checked (x : F32) : Result (Option I32) :=
  ok (FScalar.toIScalarChecked .I32 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f32, i32>"]
def F32.Insts.CoreConvertNumFloatToIntI32 : core.convert.num.FloatToInt F32 I32 := {
  to_int_unchecked := F32.Insts.CoreConvertNumFloatToIntI32.to_int_unchecked
  to_int_saturating := F32.Insts.CoreConvertNumFloatToIntI32.to_int_saturating
  to_int_checked := F32.Insts.CoreConvertNumFloatToIntI32.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i64>}::to_int_unchecked"]
def F32.Insts.CoreConvertNumFloatToIntI64.to_int_unchecked (x : F32) : Result I64 :=
  FScalar.toIScalarUnchecked .I64 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i64>}::to_int_saturating"]
def F32.Insts.CoreConvertNumFloatToIntI64.to_int_saturating (x : F32) : Result I64 :=
  ok (FScalar.toIScalarSat .I64 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i64>}::to_int_checked"]
def F32.Insts.CoreConvertNumFloatToIntI64.to_int_checked (x : F32) : Result (Option I64) :=
  ok (FScalar.toIScalarChecked .I64 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f32, i64>"]
def F32.Insts.CoreConvertNumFloatToIntI64 : core.convert.num.FloatToInt F32 I64 := {
  to_int_unchecked := F32.Insts.CoreConvertNumFloatToIntI64.to_int_unchecked
  to_int_saturating := F32.Insts.CoreConvertNumFloatToIntI64.to_int_saturating
  to_int_checked := F32.Insts.CoreConvertNumFloatToIntI64.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i128>}::to_int_unchecked"]
def F32.Insts.CoreConvertNumFloatToIntI128.to_int_unchecked (x : F32) : Result I128 :=
  FScalar.toIScalarUnchecked .I128 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i128>}::to_int_saturating"]
def F32.Insts.CoreConvertNumFloatToIntI128.to_int_saturating (x : F32) : Result I128 :=
  ok (FScalar.toIScalarSat .I128 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, i128>}::to_int_checked"]
def F32.Insts.CoreConvertNumFloatToIntI128.to_int_checked (x : F32) : Result (Option I128) :=
  ok (FScalar.toIScalarChecked .I128 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f32, i128>"]
def F32.Insts.CoreConvertNumFloatToIntI128 : core.convert.num.FloatToInt F32 I128 := {
  to_int_unchecked := F32.Insts.CoreConvertNumFloatToIntI128.to_int_unchecked
  to_int_saturating := F32.Insts.CoreConvertNumFloatToIntI128.to_int_saturating
  to_int_checked := F32.Insts.CoreConvertNumFloatToIntI128.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, isize>}::to_int_unchecked"]
def F32.Insts.CoreConvertNumFloatToIntIsize.to_int_unchecked (x : F32) : Result Isize :=
  FScalar.toIScalarUnchecked .Isize x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, isize>}::to_int_saturating"]
def F32.Insts.CoreConvertNumFloatToIntIsize.to_int_saturating (x : F32) : Result Isize :=
  ok (FScalar.toIScalarSat .Isize x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f32, isize>}::to_int_checked"]
def F32.Insts.CoreConvertNumFloatToIntIsize.to_int_checked (x : F32) : Result (Option Isize) :=
  ok (FScalar.toIScalarChecked .Isize x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f32, isize>"]
def F32.Insts.CoreConvertNumFloatToIntIsize : core.convert.num.FloatToInt F32 Isize := {
  to_int_unchecked := F32.Insts.CoreConvertNumFloatToIntIsize.to_int_unchecked
  to_int_saturating := F32.Insts.CoreConvertNumFloatToIntIsize.to_int_saturating
  to_int_checked := F32.Insts.CoreConvertNumFloatToIntIsize.to_int_checked
}

/-! ## `f64` -/

@[rust_fun "core::clone::impls::{core::clone::Clone<f64>}::clone"]
def F64.Insts.CoreCloneClone.clone (x : F64) : Result F64 :=
  ok x

@[reducible, rust_trait_impl "core::clone::Clone<f64>"]
def F64.Insts.CoreCloneClone : core.clone.Clone F64 := {
  clone := F64.Insts.CoreCloneClone.clone
}

@[reducible, rust_trait_impl "core::marker::Copy<f64>"]
def F64.Insts.CoreMarkerCopy : core.marker.Copy F64 := {
  cloneInst := F64.Insts.CoreCloneClone
}

@[reducible, rust_trait_impl "core::marker::Sized<f64>"]
def F64.Insts.CoreMarkerSized : core.marker.Sized F64 := {
  SIZE := 8#usize
}

@[rust_fun "core::cmp::impls::{core::cmp::PartialEq<f64, f64>}::eq"]
def F64.Insts.CoreCmpPartialEqF64.eq (x other : F64) : Result Bool :=
  ok (FScalar.eq x other)

@[rust_fun "core::cmp::impls::{core::cmp::PartialEq<f64, f64>}::ne"]
def F64.Insts.CoreCmpPartialEqF64.ne (x other : F64) : Result Bool :=
  ok (FScalar.ne x other)

@[reducible, rust_trait_impl "core::cmp::PartialEq<f64, f64>"]
def F64.Insts.CoreCmpPartialEqF64 : core.cmp.PartialEq F64 F64 := {
  eq := F64.Insts.CoreCmpPartialEqF64.eq
  ne := F64.Insts.CoreCmpPartialEqF64.ne
}

@[rust_fun "core::cmp::impls::{core::cmp::PartialOrd<f64, f64>}::partial_cmp"]
def F64.Insts.CoreCmpPartialOrdF64.partial_cmp (x other : F64) : Result (Option Ordering) :=
  ok (FScalar.partialCmp x other)

@[rust_fun "core::cmp::impls::{core::cmp::PartialOrd<f64, f64>}::lt"]
def F64.Insts.CoreCmpPartialOrdF64.lt (x other : F64) : Result Bool :=
  ok (FScalar.lt x other)

@[rust_fun "core::cmp::impls::{core::cmp::PartialOrd<f64, f64>}::le"]
def F64.Insts.CoreCmpPartialOrdF64.le (x other : F64) : Result Bool :=
  ok (FScalar.le x other)

@[rust_fun "core::cmp::impls::{core::cmp::PartialOrd<f64, f64>}::gt"]
def F64.Insts.CoreCmpPartialOrdF64.gt (x other : F64) : Result Bool :=
  ok (FScalar.gt x other)

@[rust_fun "core::cmp::impls::{core::cmp::PartialOrd<f64, f64>}::ge"]
def F64.Insts.CoreCmpPartialOrdF64.ge (x other : F64) : Result Bool :=
  ok (FScalar.ge x other)

@[reducible, rust_trait_impl "core::cmp::PartialOrd<f64, f64>"]
def F64.Insts.CoreCmpPartialOrdF64 : core.cmp.PartialOrd F64 F64 := {
  partialEqInst := F64.Insts.CoreCmpPartialEqF64
  partial_cmp := F64.Insts.CoreCmpPartialOrdF64.partial_cmp
  lt := F64.Insts.CoreCmpPartialOrdF64.lt
  le := F64.Insts.CoreCmpPartialOrdF64.le
  gt := F64.Insts.CoreCmpPartialOrdF64.gt
  ge := F64.Insts.CoreCmpPartialOrdF64.ge
}

@[rust_fun "core::default::{core::default::Default<f64>}::default"]
def F64.Insts.CoreDefaultDefault.default : Result F64 :=
  ok (FScalar.zero .F64)

@[reducible, rust_trait_impl "core::default::Default<f64>"]
def F64.Insts.CoreDefaultDefault : core.default.Default F64 := {
  default := F64.Insts.CoreDefaultDefault.default
}

@[rust_fun "core::convert::num::{core::convert::From<f64, bool>}::from"]
def F64.Insts.CoreConvertFromBool.from (x : Bool) : Result F64 :=
  ok (FScalar.ofInt .F64 (if x then 1 else 0))

@[reducible, rust_trait_impl "core::convert::From<f64, bool>"]
def F64.Insts.CoreConvertFromBool : core.convert.From F64 Bool := {
  «from» := F64.Insts.CoreConvertFromBool.from
}

@[rust_fun "core::convert::num::{core::convert::From<f64, i8>}::from"]
def F64.Insts.CoreConvertFromI8.from (x : I8) : Result F64 :=
  ok (FScalar.ofIScalar .F64 x)

@[reducible, rust_trait_impl "core::convert::From<f64, i8>"]
def F64.Insts.CoreConvertFromI8 : core.convert.From F64 I8 := {
  «from» := F64.Insts.CoreConvertFromI8.from
}

@[rust_fun "core::convert::num::{core::convert::From<f64, i16>}::from"]
def F64.Insts.CoreConvertFromI16.from (x : I16) : Result F64 :=
  ok (FScalar.ofIScalar .F64 x)

@[reducible, rust_trait_impl "core::convert::From<f64, i16>"]
def F64.Insts.CoreConvertFromI16 : core.convert.From F64 I16 := {
  «from» := F64.Insts.CoreConvertFromI16.from
}

@[rust_fun "core::convert::num::{core::convert::From<f64, i32>}::from"]
def F64.Insts.CoreConvertFromI32.from (x : I32) : Result F64 :=
  ok (FScalar.ofIScalar .F64 x)

@[reducible, rust_trait_impl "core::convert::From<f64, i32>"]
def F64.Insts.CoreConvertFromI32 : core.convert.From F64 I32 := {
  «from» := F64.Insts.CoreConvertFromI32.from
}

@[rust_fun "core::convert::num::{core::convert::From<f64, u8>}::from"]
def F64.Insts.CoreConvertFromU8.from (x : U8) : Result F64 :=
  ok (FScalar.ofUScalar .F64 x)

@[reducible, rust_trait_impl "core::convert::From<f64, u8>"]
def F64.Insts.CoreConvertFromU8 : core.convert.From F64 U8 := {
  «from» := F64.Insts.CoreConvertFromU8.from
}

@[rust_fun "core::convert::num::{core::convert::From<f64, u16>}::from"]
def F64.Insts.CoreConvertFromU16.from (x : U16) : Result F64 :=
  ok (FScalar.ofUScalar .F64 x)

@[reducible, rust_trait_impl "core::convert::From<f64, u16>"]
def F64.Insts.CoreConvertFromU16 : core.convert.From F64 U16 := {
  «from» := F64.Insts.CoreConvertFromU16.from
}

@[rust_fun "core::convert::num::{core::convert::From<f64, u32>}::from"]
def F64.Insts.CoreConvertFromU32.from (x : U32) : Result F64 :=
  ok (FScalar.ofUScalar .F64 x)

@[reducible, rust_trait_impl "core::convert::From<f64, u32>"]
def F64.Insts.CoreConvertFromU32 : core.convert.From F64 U32 := {
  «from» := F64.Insts.CoreConvertFromU32.from
}

@[rust_fun "core::convert::num::{core::convert::From<f64, f32>}::from"]
def F64.Insts.CoreConvertFromF32.from (x : F32) : Result F64 :=
  ok (FScalar.cast .F64 x)

@[reducible, rust_trait_impl "core::convert::From<f64, f32>"]
def F64.Insts.CoreConvertFromF32 : core.convert.From F64 F32 := {
  «from» := F64.Insts.CoreConvertFromF32.from
}

@[rust_fun "core::ops::arith::{core::ops::arith::Add<f64, f64, f64>}::add"]
def F64.Insts.CoreOpsArithAddF64F64.add (x other : F64) : Result F64 :=
  ok (FScalar.add x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Add<f64, &'0 f64, f64>}::add"]
def F64.Insts.CoreOpsArithAddShared0F64F64.add (x other : F64) : Result F64 :=
  ok (FScalar.add x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Add<&'0 f64, f64, f64>}::add"]
def Shared0F64.Insts.CoreOpsArithAddF64F64.add (x other : F64) : Result F64 :=
  ok (FScalar.add x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Add<&'1 f64, &'0 f64, f64>}::add"]
def Shared1F64.Insts.CoreOpsArithAddShared0F64F64.add (x other : F64) : Result F64 :=
  ok (FScalar.add x other)

@[rust_fun "core::ops::arith::{core::ops::arith::AddAssign<f64, f64>}::add_assign"]
def F64.Insts.CoreOpsArithAddAssignF64.add_assign (x other : F64) : Result F64 :=
  ok (FScalar.add x other)

@[rust_fun "core::ops::arith::{core::ops::arith::AddAssign<f64, &'0 f64>}::add_assign"]
def F64.Insts.CoreOpsArithAddAssignShared0F64.add_assign (x other : F64) : Result F64 :=
  ok (FScalar.add x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Sub<f64, f64, f64>}::sub"]
def F64.Insts.CoreOpsArithSubF64F64.sub (x other : F64) : Result F64 :=
  ok (FScalar.sub x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Sub<f64, &'0 f64, f64>}::sub"]
def F64.Insts.CoreOpsArithSubShared0F64F64.sub (x other : F64) : Result F64 :=
  ok (FScalar.sub x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Sub<&'0 f64, f64, f64>}::sub"]
def Shared0F64.Insts.CoreOpsArithSubF64F64.sub (x other : F64) : Result F64 :=
  ok (FScalar.sub x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Sub<&'1 f64, &'0 f64, f64>}::sub"]
def Shared1F64.Insts.CoreOpsArithSubShared0F64F64.sub (x other : F64) : Result F64 :=
  ok (FScalar.sub x other)

@[rust_fun "core::ops::arith::{core::ops::arith::SubAssign<f64, f64>}::sub_assign"]
def F64.Insts.CoreOpsArithSubAssignF64.sub_assign (x other : F64) : Result F64 :=
  ok (FScalar.sub x other)

@[rust_fun "core::ops::arith::{core::ops::arith::SubAssign<f64, &'0 f64>}::sub_assign"]
def F64.Insts.CoreOpsArithSubAssignShared0F64.sub_assign (x other : F64) : Result F64 :=
  ok (FScalar.sub x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Mul<f64, f64, f64>}::mul"]
def F64.Insts.CoreOpsArithMulF64F64.mul (x other : F64) : Result F64 :=
  ok (FScalar.mul x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Mul<f64, &'0 f64, f64>}::mul"]
def F64.Insts.CoreOpsArithMulShared0F64F64.mul (x other : F64) : Result F64 :=
  ok (FScalar.mul x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Mul<&'0 f64, f64, f64>}::mul"]
def Shared0F64.Insts.CoreOpsArithMulF64F64.mul (x other : F64) : Result F64 :=
  ok (FScalar.mul x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Mul<&'1 f64, &'0 f64, f64>}::mul"]
def Shared1F64.Insts.CoreOpsArithMulShared0F64F64.mul (x other : F64) : Result F64 :=
  ok (FScalar.mul x other)

@[rust_fun "core::ops::arith::{core::ops::arith::MulAssign<f64, f64>}::mul_assign"]
def F64.Insts.CoreOpsArithMulAssignF64.mul_assign (x other : F64) : Result F64 :=
  ok (FScalar.mul x other)

@[rust_fun "core::ops::arith::{core::ops::arith::MulAssign<f64, &'0 f64>}::mul_assign"]
def F64.Insts.CoreOpsArithMulAssignShared0F64.mul_assign (x other : F64) : Result F64 :=
  ok (FScalar.mul x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Div<f64, f64, f64>}::div"]
def F64.Insts.CoreOpsArithDivF64F64.div (x other : F64) : Result F64 :=
  ok (FScalar.div x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Div<f64, &'0 f64, f64>}::div"]
def F64.Insts.CoreOpsArithDivShared0F64F64.div (x other : F64) : Result F64 :=
  ok (FScalar.div x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Div<&'0 f64, f64, f64>}::div"]
def Shared0F64.Insts.CoreOpsArithDivF64F64.div (x other : F64) : Result F64 :=
  ok (FScalar.div x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Div<&'1 f64, &'0 f64, f64>}::div"]
def Shared1F64.Insts.CoreOpsArithDivShared0F64F64.div (x other : F64) : Result F64 :=
  ok (FScalar.div x other)

@[rust_fun "core::ops::arith::{core::ops::arith::DivAssign<f64, f64>}::div_assign"]
def F64.Insts.CoreOpsArithDivAssignF64.div_assign (x other : F64) : Result F64 :=
  ok (FScalar.div x other)

@[rust_fun "core::ops::arith::{core::ops::arith::DivAssign<f64, &'0 f64>}::div_assign"]
def F64.Insts.CoreOpsArithDivAssignShared0F64.div_assign (x other : F64) : Result F64 :=
  ok (FScalar.div x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Rem<f64, f64, f64>}::rem"]
def F64.Insts.CoreOpsArithRemF64F64.rem (x other : F64) : Result F64 :=
  ok (FScalar.rem x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Rem<f64, &'0 f64, f64>}::rem"]
def F64.Insts.CoreOpsArithRemShared0F64F64.rem (x other : F64) : Result F64 :=
  ok (FScalar.rem x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Rem<&'0 f64, f64, f64>}::rem"]
def Shared0F64.Insts.CoreOpsArithRemF64F64.rem (x other : F64) : Result F64 :=
  ok (FScalar.rem x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Rem<&'1 f64, &'0 f64, f64>}::rem"]
def Shared1F64.Insts.CoreOpsArithRemShared0F64F64.rem (x other : F64) : Result F64 :=
  ok (FScalar.rem x other)

@[rust_fun "core::ops::arith::{core::ops::arith::RemAssign<f64, f64>}::rem_assign"]
def F64.Insts.CoreOpsArithRemAssignF64.rem_assign (x other : F64) : Result F64 :=
  ok (FScalar.rem x other)

@[rust_fun "core::ops::arith::{core::ops::arith::RemAssign<f64, &'0 f64>}::rem_assign"]
def F64.Insts.CoreOpsArithRemAssignShared0F64.rem_assign (x other : F64) : Result F64 :=
  ok (FScalar.rem x other)

@[rust_fun "core::ops::arith::{core::ops::arith::Neg<f64, f64>}::neg"]
def F64.Insts.CoreOpsArithNegF64.neg (x : F64) : Result F64 :=
  ok (FScalar.neg x)

@[rust_fun "core::ops::arith::{core::ops::arith::Neg<&'0 f64, f64>}::neg"]
def Shared0F64.Insts.CoreOpsArithNegF64.neg (x : F64) : Result F64 :=
  ok (FScalar.neg x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u8>}::to_int_unchecked"]
def F64.Insts.CoreConvertNumFloatToIntU8.to_int_unchecked (x : F64) : Result U8 :=
  FScalar.toUScalarUnchecked .U8 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u8>}::to_int_saturating"]
def F64.Insts.CoreConvertNumFloatToIntU8.to_int_saturating (x : F64) : Result U8 :=
  ok (FScalar.toUScalarSat .U8 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u8>}::to_int_checked"]
def F64.Insts.CoreConvertNumFloatToIntU8.to_int_checked (x : F64) : Result (Option U8) :=
  ok (FScalar.toUScalarChecked .U8 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f64, u8>"]
def F64.Insts.CoreConvertNumFloatToIntU8 : core.convert.num.FloatToInt F64 U8 := {
  to_int_unchecked := F64.Insts.CoreConvertNumFloatToIntU8.to_int_unchecked
  to_int_saturating := F64.Insts.CoreConvertNumFloatToIntU8.to_int_saturating
  to_int_checked := F64.Insts.CoreConvertNumFloatToIntU8.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u16>}::to_int_unchecked"]
def F64.Insts.CoreConvertNumFloatToIntU16.to_int_unchecked (x : F64) : Result U16 :=
  FScalar.toUScalarUnchecked .U16 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u16>}::to_int_saturating"]
def F64.Insts.CoreConvertNumFloatToIntU16.to_int_saturating (x : F64) : Result U16 :=
  ok (FScalar.toUScalarSat .U16 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u16>}::to_int_checked"]
def F64.Insts.CoreConvertNumFloatToIntU16.to_int_checked (x : F64) : Result (Option U16) :=
  ok (FScalar.toUScalarChecked .U16 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f64, u16>"]
def F64.Insts.CoreConvertNumFloatToIntU16 : core.convert.num.FloatToInt F64 U16 := {
  to_int_unchecked := F64.Insts.CoreConvertNumFloatToIntU16.to_int_unchecked
  to_int_saturating := F64.Insts.CoreConvertNumFloatToIntU16.to_int_saturating
  to_int_checked := F64.Insts.CoreConvertNumFloatToIntU16.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u32>}::to_int_unchecked"]
def F64.Insts.CoreConvertNumFloatToIntU32.to_int_unchecked (x : F64) : Result U32 :=
  FScalar.toUScalarUnchecked .U32 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u32>}::to_int_saturating"]
def F64.Insts.CoreConvertNumFloatToIntU32.to_int_saturating (x : F64) : Result U32 :=
  ok (FScalar.toUScalarSat .U32 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u32>}::to_int_checked"]
def F64.Insts.CoreConvertNumFloatToIntU32.to_int_checked (x : F64) : Result (Option U32) :=
  ok (FScalar.toUScalarChecked .U32 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f64, u32>"]
def F64.Insts.CoreConvertNumFloatToIntU32 : core.convert.num.FloatToInt F64 U32 := {
  to_int_unchecked := F64.Insts.CoreConvertNumFloatToIntU32.to_int_unchecked
  to_int_saturating := F64.Insts.CoreConvertNumFloatToIntU32.to_int_saturating
  to_int_checked := F64.Insts.CoreConvertNumFloatToIntU32.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u64>}::to_int_unchecked"]
def F64.Insts.CoreConvertNumFloatToIntU64.to_int_unchecked (x : F64) : Result U64 :=
  FScalar.toUScalarUnchecked .U64 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u64>}::to_int_saturating"]
def F64.Insts.CoreConvertNumFloatToIntU64.to_int_saturating (x : F64) : Result U64 :=
  ok (FScalar.toUScalarSat .U64 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u64>}::to_int_checked"]
def F64.Insts.CoreConvertNumFloatToIntU64.to_int_checked (x : F64) : Result (Option U64) :=
  ok (FScalar.toUScalarChecked .U64 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f64, u64>"]
def F64.Insts.CoreConvertNumFloatToIntU64 : core.convert.num.FloatToInt F64 U64 := {
  to_int_unchecked := F64.Insts.CoreConvertNumFloatToIntU64.to_int_unchecked
  to_int_saturating := F64.Insts.CoreConvertNumFloatToIntU64.to_int_saturating
  to_int_checked := F64.Insts.CoreConvertNumFloatToIntU64.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u128>}::to_int_unchecked"]
def F64.Insts.CoreConvertNumFloatToIntU128.to_int_unchecked (x : F64) : Result U128 :=
  FScalar.toUScalarUnchecked .U128 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u128>}::to_int_saturating"]
def F64.Insts.CoreConvertNumFloatToIntU128.to_int_saturating (x : F64) : Result U128 :=
  ok (FScalar.toUScalarSat .U128 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, u128>}::to_int_checked"]
def F64.Insts.CoreConvertNumFloatToIntU128.to_int_checked (x : F64) : Result (Option U128) :=
  ok (FScalar.toUScalarChecked .U128 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f64, u128>"]
def F64.Insts.CoreConvertNumFloatToIntU128 : core.convert.num.FloatToInt F64 U128 := {
  to_int_unchecked := F64.Insts.CoreConvertNumFloatToIntU128.to_int_unchecked
  to_int_saturating := F64.Insts.CoreConvertNumFloatToIntU128.to_int_saturating
  to_int_checked := F64.Insts.CoreConvertNumFloatToIntU128.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, usize>}::to_int_unchecked"]
def F64.Insts.CoreConvertNumFloatToIntUsize.to_int_unchecked (x : F64) : Result Usize :=
  FScalar.toUScalarUnchecked .Usize x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, usize>}::to_int_saturating"]
def F64.Insts.CoreConvertNumFloatToIntUsize.to_int_saturating (x : F64) : Result Usize :=
  ok (FScalar.toUScalarSat .Usize x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, usize>}::to_int_checked"]
def F64.Insts.CoreConvertNumFloatToIntUsize.to_int_checked (x : F64) : Result (Option Usize) :=
  ok (FScalar.toUScalarChecked .Usize x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f64, usize>"]
def F64.Insts.CoreConvertNumFloatToIntUsize : core.convert.num.FloatToInt F64 Usize := {
  to_int_unchecked := F64.Insts.CoreConvertNumFloatToIntUsize.to_int_unchecked
  to_int_saturating := F64.Insts.CoreConvertNumFloatToIntUsize.to_int_saturating
  to_int_checked := F64.Insts.CoreConvertNumFloatToIntUsize.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i8>}::to_int_unchecked"]
def F64.Insts.CoreConvertNumFloatToIntI8.to_int_unchecked (x : F64) : Result I8 :=
  FScalar.toIScalarUnchecked .I8 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i8>}::to_int_saturating"]
def F64.Insts.CoreConvertNumFloatToIntI8.to_int_saturating (x : F64) : Result I8 :=
  ok (FScalar.toIScalarSat .I8 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i8>}::to_int_checked"]
def F64.Insts.CoreConvertNumFloatToIntI8.to_int_checked (x : F64) : Result (Option I8) :=
  ok (FScalar.toIScalarChecked .I8 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f64, i8>"]
def F64.Insts.CoreConvertNumFloatToIntI8 : core.convert.num.FloatToInt F64 I8 := {
  to_int_unchecked := F64.Insts.CoreConvertNumFloatToIntI8.to_int_unchecked
  to_int_saturating := F64.Insts.CoreConvertNumFloatToIntI8.to_int_saturating
  to_int_checked := F64.Insts.CoreConvertNumFloatToIntI8.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i16>}::to_int_unchecked"]
def F64.Insts.CoreConvertNumFloatToIntI16.to_int_unchecked (x : F64) : Result I16 :=
  FScalar.toIScalarUnchecked .I16 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i16>}::to_int_saturating"]
def F64.Insts.CoreConvertNumFloatToIntI16.to_int_saturating (x : F64) : Result I16 :=
  ok (FScalar.toIScalarSat .I16 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i16>}::to_int_checked"]
def F64.Insts.CoreConvertNumFloatToIntI16.to_int_checked (x : F64) : Result (Option I16) :=
  ok (FScalar.toIScalarChecked .I16 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f64, i16>"]
def F64.Insts.CoreConvertNumFloatToIntI16 : core.convert.num.FloatToInt F64 I16 := {
  to_int_unchecked := F64.Insts.CoreConvertNumFloatToIntI16.to_int_unchecked
  to_int_saturating := F64.Insts.CoreConvertNumFloatToIntI16.to_int_saturating
  to_int_checked := F64.Insts.CoreConvertNumFloatToIntI16.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i32>}::to_int_unchecked"]
def F64.Insts.CoreConvertNumFloatToIntI32.to_int_unchecked (x : F64) : Result I32 :=
  FScalar.toIScalarUnchecked .I32 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i32>}::to_int_saturating"]
def F64.Insts.CoreConvertNumFloatToIntI32.to_int_saturating (x : F64) : Result I32 :=
  ok (FScalar.toIScalarSat .I32 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i32>}::to_int_checked"]
def F64.Insts.CoreConvertNumFloatToIntI32.to_int_checked (x : F64) : Result (Option I32) :=
  ok (FScalar.toIScalarChecked .I32 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f64, i32>"]
def F64.Insts.CoreConvertNumFloatToIntI32 : core.convert.num.FloatToInt F64 I32 := {
  to_int_unchecked := F64.Insts.CoreConvertNumFloatToIntI32.to_int_unchecked
  to_int_saturating := F64.Insts.CoreConvertNumFloatToIntI32.to_int_saturating
  to_int_checked := F64.Insts.CoreConvertNumFloatToIntI32.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i64>}::to_int_unchecked"]
def F64.Insts.CoreConvertNumFloatToIntI64.to_int_unchecked (x : F64) : Result I64 :=
  FScalar.toIScalarUnchecked .I64 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i64>}::to_int_saturating"]
def F64.Insts.CoreConvertNumFloatToIntI64.to_int_saturating (x : F64) : Result I64 :=
  ok (FScalar.toIScalarSat .I64 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i64>}::to_int_checked"]
def F64.Insts.CoreConvertNumFloatToIntI64.to_int_checked (x : F64) : Result (Option I64) :=
  ok (FScalar.toIScalarChecked .I64 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f64, i64>"]
def F64.Insts.CoreConvertNumFloatToIntI64 : core.convert.num.FloatToInt F64 I64 := {
  to_int_unchecked := F64.Insts.CoreConvertNumFloatToIntI64.to_int_unchecked
  to_int_saturating := F64.Insts.CoreConvertNumFloatToIntI64.to_int_saturating
  to_int_checked := F64.Insts.CoreConvertNumFloatToIntI64.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i128>}::to_int_unchecked"]
def F64.Insts.CoreConvertNumFloatToIntI128.to_int_unchecked (x : F64) : Result I128 :=
  FScalar.toIScalarUnchecked .I128 x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i128>}::to_int_saturating"]
def F64.Insts.CoreConvertNumFloatToIntI128.to_int_saturating (x : F64) : Result I128 :=
  ok (FScalar.toIScalarSat .I128 x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, i128>}::to_int_checked"]
def F64.Insts.CoreConvertNumFloatToIntI128.to_int_checked (x : F64) : Result (Option I128) :=
  ok (FScalar.toIScalarChecked .I128 x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f64, i128>"]
def F64.Insts.CoreConvertNumFloatToIntI128 : core.convert.num.FloatToInt F64 I128 := {
  to_int_unchecked := F64.Insts.CoreConvertNumFloatToIntI128.to_int_unchecked
  to_int_saturating := F64.Insts.CoreConvertNumFloatToIntI128.to_int_saturating
  to_int_checked := F64.Insts.CoreConvertNumFloatToIntI128.to_int_checked
}

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, isize>}::to_int_unchecked"]
def F64.Insts.CoreConvertNumFloatToIntIsize.to_int_unchecked (x : F64) : Result Isize :=
  FScalar.toIScalarUnchecked .Isize x

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, isize>}::to_int_saturating"]
def F64.Insts.CoreConvertNumFloatToIntIsize.to_int_saturating (x : F64) : Result Isize :=
  ok (FScalar.toIScalarSat .Isize x)

@[rust_fun "core::convert::num::{core::convert::num::FloatToInt<f64, isize>}::to_int_checked"]
def F64.Insts.CoreConvertNumFloatToIntIsize.to_int_checked (x : F64) : Result (Option Isize) :=
  ok (FScalar.toIScalarChecked .Isize x)

@[reducible, rust_trait_impl "core::convert::num::FloatToInt<f64, isize>"]
def F64.Insts.CoreConvertNumFloatToIntIsize : core.convert.num.FloatToInt F64 Isize := {
  to_int_unchecked := F64.Insts.CoreConvertNumFloatToIntIsize.to_int_unchecked
  to_int_saturating := F64.Insts.CoreConvertNumFloatToIntIsize.to_int_saturating
  to_int_checked := F64.Insts.CoreConvertNumFloatToIntIsize.to_int_checked
}

end Aeneas.Std
