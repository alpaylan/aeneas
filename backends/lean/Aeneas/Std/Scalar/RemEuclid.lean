module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Elab
public import Aeneas.Std.Scalar.Ops.Rem
public import Aeneas.Std.Scalar.CheckedOps.Rem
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

/-! ## `{u8,i8,...}::checked_rem_euclid`

Model of <https://doc.rust-lang.org/std/primitive.i32.html#method.checked_rem_euclid>: `None`
exactly where `rem_euclid` panics (`rhs == 0`, and `self == MIN && rhs == -1` on the signed
integers), otherwise `Some (self.rem_euclid(rhs))`. On the unsigned integers it is
`checked_rem`. -/

@[expose] def IScalar.checked_rem_euclid {ty : IScalarTy} (x y : IScalar ty) : Option (IScalar ty) :=
  if y.val = 0 ∨ (x.val = IScalar.min ty ∧ y.val = -1) then none
  else IScalar.tryMkOpt ty (x.val % y.val)

@[expose, rust_fun "core::num::{i8}::checked_rem_euclid" -canFail]
def core.num.I8.checked_rem_euclid (x y : I8) : Option I8 := IScalar.checked_rem_euclid x y

@[expose, rust_fun "core::num::{i16}::checked_rem_euclid" -canFail]
def core.num.I16.checked_rem_euclid (x y : I16) : Option I16 := IScalar.checked_rem_euclid x y

@[expose, rust_fun "core::num::{i32}::checked_rem_euclid" -canFail]
def core.num.I32.checked_rem_euclid (x y : I32) : Option I32 := IScalar.checked_rem_euclid x y

@[expose, rust_fun "core::num::{i64}::checked_rem_euclid" -canFail]
def core.num.I64.checked_rem_euclid (x y : I64) : Option I64 := IScalar.checked_rem_euclid x y

@[expose, rust_fun "core::num::{i128}::checked_rem_euclid" -canFail]
def core.num.I128.checked_rem_euclid (x y : I128) : Option I128 := IScalar.checked_rem_euclid x y

@[expose, rust_fun "core::num::{isize}::checked_rem_euclid" -canFail]
def core.num.Isize.checked_rem_euclid (x y : Isize) : Option Isize := IScalar.checked_rem_euclid x y

@[expose, rust_fun "core::num::{u8}::checked_rem_euclid" -canFail]
def core.num.U8.checked_rem_euclid (x y : U8) : Option U8 := core.num.checked_rem_UScalar x y

@[expose, rust_fun "core::num::{u16}::checked_rem_euclid" -canFail]
def core.num.U16.checked_rem_euclid (x y : U16) : Option U16 := core.num.checked_rem_UScalar x y

@[expose, rust_fun "core::num::{u32}::checked_rem_euclid" -canFail]
def core.num.U32.checked_rem_euclid (x y : U32) : Option U32 := core.num.checked_rem_UScalar x y

@[expose, rust_fun "core::num::{u64}::checked_rem_euclid" -canFail]
def core.num.U64.checked_rem_euclid (x y : U64) : Option U64 := core.num.checked_rem_UScalar x y

@[expose, rust_fun "core::num::{u128}::checked_rem_euclid" -canFail]
def core.num.U128.checked_rem_euclid (x y : U128) : Option U128 := core.num.checked_rem_UScalar x y

@[expose, rust_fun "core::num::{usize}::checked_rem_euclid" -canFail]
def core.num.Usize.checked_rem_euclid (x y : Usize) : Option Usize := core.num.checked_rem_UScalar x y

/-- Spec theorem for the signed `checked_rem_euclid`. -/
theorem IScalar.checked_rem_euclid_spec {ty : IScalarTy} (x y : IScalar ty) :
  match IScalar.checked_rem_euclid x y with
  | some z => y.val ≠ 0 ∧ ¬ (x.val = IScalar.min ty ∧ y.val = -1) ∧ z.val = x.val % y.val
  | none => y.val = 0 ∨ (x.val = IScalar.min ty ∧ y.val = -1) := by
  by_cases hc : y.val = 0 ∨ (x.val = IScalar.min ty ∧ y.val = -1)
  · simp only [IScalar.checked_rem_euclid, hc, ↓reduceIte]
  · simp only [IScalar.checked_rem_euclid, hc, ↓reduceIte]
    have hy : y.val ≠ 0 := by tauto
    have h := tryMkOpt_eq ty (x.val % y.val)
    have := IScalar.hBounds y
    have h0 := Int.emod_nonneg x.val hy
    have h1 := Int.emod_lt x.val hy
    simp [inBounds] at h
    split at h <;> simp_all; grind

iscalar
/-- `core::num::{i8,…,isize}::checked_rem_euclid`: `none` iff `y = 0` or `(x, y) = (MIN, -1)`,
    otherwise `x.val % y.val` (`Int.emod`). -/
@[step_pure core.num.«%S».checked_rem_euclid x y]
theorem core.num.«%S».checked_rem_euclid_spec (x y : «%S») :
  match core.num.«%S».checked_rem_euclid x y with
  | some z => y.val ≠ 0 ∧ ¬ (x.val = IScalar.min IScalarTy.«%S» ∧ y.val = -1) ∧
      z.val = x.val % y.val
  | none => y.val = 0 ∨ (x.val = IScalar.min IScalarTy.«%S» ∧ y.val = -1) := by
  have := IScalar.checked_rem_euclid_spec x y
  simp_all only [core.num.«%S».checked_rem_euclid]
  cases h : IScalar.checked_rem_euclid x y <;> simp_all

uscalar
/-- `core::num::{u8,…,usize}::checked_rem_euclid`: `none` iff `y = 0`, otherwise
    `x.val % y.val`. -/
@[step_pure core.num.«%S».checked_rem_euclid x y]
theorem core.num.«%S».checked_rem_euclid_spec (x y : «%S») :
  match core.num.«%S».checked_rem_euclid x y with
  | some z => y.val ≠ 0 ∧ z.val = x.val % y.val
  | none => y.val = 0 := by
  have := core.num.checked_rem_UScalar_bv_spec x y
  simp_all only [core.num.«%S».checked_rem_euclid]
  cases h : core.num.checked_rem_UScalar x y <;> simp_all

end Aeneas.Std
