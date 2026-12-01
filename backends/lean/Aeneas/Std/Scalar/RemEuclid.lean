module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Elab
public import Aeneas.Std.Scalar.Ops.Rem
public section

namespace Aeneas.Std

open Result Error ScalarElab WP

/-! ## `{u8,i8,...}::rem_euclid`

Model of `rem_euclid` (<https://doc.rust-lang.org/std/primitive.i32.html#method.rem_euclid>): the
least nonnegative remainder of `self (mod rhs)`, i.e., Lean's `Int.emod`. Like `%`, it panics
when `rhs == 0`, and on the signed integers when `self == MIN && rhs == -1` (the overflow of the
division, even though the mathematical result `0` is in bounds). On the unsigned integers it
is `%`. -/

@[expose] def IScalar.rem_euclid {ty : IScalarTy} (x y : IScalar ty) : Result (IScalar ty) :=
  if y.val = 0 then fail divisionByZero
  else if x.val = IScalar.min ty ∧ y.val = -1 then fail integerOverflow
  else IScalar.tryMk ty (x.val % y.val)

@[expose, rust_fun "core::num::{i8}::rem_euclid"]
def core.num.I8.rem_euclid (x y : I8) : Result I8 := IScalar.rem_euclid x y

@[expose, rust_fun "core::num::{i16}::rem_euclid"]
def core.num.I16.rem_euclid (x y : I16) : Result I16 := IScalar.rem_euclid x y

@[expose, rust_fun "core::num::{i32}::rem_euclid"]
def core.num.I32.rem_euclid (x y : I32) : Result I32 := IScalar.rem_euclid x y

@[expose, rust_fun "core::num::{i64}::rem_euclid"]
def core.num.I64.rem_euclid (x y : I64) : Result I64 := IScalar.rem_euclid x y

@[expose, rust_fun "core::num::{i128}::rem_euclid"]
def core.num.I128.rem_euclid (x y : I128) : Result I128 := IScalar.rem_euclid x y

@[expose, rust_fun "core::num::{isize}::rem_euclid"]
def core.num.Isize.rem_euclid (x y : Isize) : Result Isize := IScalar.rem_euclid x y

@[expose, rust_fun "core::num::{u8}::rem_euclid"]
def core.num.U8.rem_euclid (x y : U8) : Result U8 := UScalar.rem x y

@[expose, rust_fun "core::num::{u16}::rem_euclid"]
def core.num.U16.rem_euclid (x y : U16) : Result U16 := UScalar.rem x y

@[expose, rust_fun "core::num::{u32}::rem_euclid"]
def core.num.U32.rem_euclid (x y : U32) : Result U32 := UScalar.rem x y

@[expose, rust_fun "core::num::{u64}::rem_euclid"]
def core.num.U64.rem_euclid (x y : U64) : Result U64 := UScalar.rem x y

@[expose, rust_fun "core::num::{u128}::rem_euclid"]
def core.num.U128.rem_euclid (x y : U128) : Result U128 := UScalar.rem x y

@[expose, rust_fun "core::num::{usize}::rem_euclid"]
def core.num.Usize.rem_euclid (x y : Usize) : Result Usize := UScalar.rem x y

/-- `rem_euclid` fails when the divisor is zero, where Rust panics. -/
theorem IScalar.rem_euclid_zero {ty : IScalarTy} (x y : IScalar ty) (hy : y.val = 0) :
    IScalar.rem_euclid x y = fail divisionByZero := by
  simp [IScalar.rem_euclid, hy]

/-- `rem_euclid` fails on `MIN, -1`, where Rust panics. -/
theorem IScalar.rem_euclid_overflow {ty : IScalarTy} (x y : IScalar ty)
    (hx : x.val = IScalar.min ty) (hy : y.val = -1) :
    IScalar.rem_euclid x y = fail integerOverflow := by
  simp [IScalar.rem_euclid, hx, hy]

/-- Spec theorem for `rem_euclid`: the result is `x.val % y.val` (`Int.emod`, which is
    nonnegative), if `y` is not zero and the division doesn't overflow. -/
theorem IScalar.rem_euclid.spec {ty : IScalarTy} (x y : IScalar ty) (hy : y.val ≠ 0)
    (hNoOverflow : ¬ (x.val = IScalar.min ty ∧ y.val = -1)) :
    IScalar.rem_euclid x y ⦃ (z : IScalar ty) => z.val = x.val % y.val ⦄ := by
  have h := tryMk_eq ty (x.val % y.val)
  have := IScalar.hBounds y
  have h0 := Int.emod_nonneg x.val hy
  have h1 := Int.emod_lt x.val hy
  simp only [IScalar.rem_euclid, hy, hNoOverflow, ↓reduceIte]
  simp [inBounds] at h
  split at h <;> simp_all; grind

iscalar
/-- `core::num::{i8,…,isize}::rem_euclid`: `x.val % y.val` (`Int.emod`), for `y ≠ 0` and
    `(x, y) ≠ (MIN, -1)`. -/
@[step]
theorem core.num.«%S».rem_euclid.spec (x y : «%S») (hy : y.val ≠ 0)
    (hNoOverflow : ¬ (x.val = IScalar.min IScalarTy.«%S» ∧ y.val = -1)) :
    core.num.«%S».rem_euclid x y ⦃ (z : «%S») => z.val = x.val % y.val ⦄ :=
  IScalar.rem_euclid.spec x y hy hNoOverflow

uscalar
/-- `core::num::{u8,…,usize}::rem_euclid`: `x.val % y.val`, for `y ≠ 0`. -/
@[step]
theorem core.num.«%S».rem_euclid.spec (x y : «%S») (hy : y.val ≠ 0) :
    core.num.«%S».rem_euclid x y ⦃ (z : «%S») => z.val = x.val % y.val ⦄ :=
  UScalar.rem_spec x hy

end Aeneas.Std
