module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Elab
public section

namespace Aeneas.Std

open Result Error ScalarElab

/-! ## `{i8,i16,...}::abs`

Model of `abs` (<https://doc.rust-lang.org/std/primitive.i32.html#method.abs>): the absolute
value. `MIN.abs()` overflows: like for the negation, we model the overflow as a failure (Rust
panics in debug mode). -/

@[expose] def IScalar.abs {ty : IScalarTy} (x : IScalar ty) : Result (IScalar ty) :=
  IScalar.tryMk ty |x.val|

@[expose, rust_fun "core::num::{i8}::abs"]
def core.num.I8.abs (x : I8) : Result I8 := IScalar.abs x

@[expose, rust_fun "core::num::{i16}::abs"]
def core.num.I16.abs (x : I16) : Result I16 := IScalar.abs x

@[expose, rust_fun "core::num::{i32}::abs"]
def core.num.I32.abs (x : I32) : Result I32 := IScalar.abs x

@[expose, rust_fun "core::num::{i64}::abs"]
def core.num.I64.abs (x : I64) : Result I64 := IScalar.abs x

@[expose, rust_fun "core::num::{i128}::abs"]
def core.num.I128.abs (x : I128) : Result I128 := IScalar.abs x

@[expose, rust_fun "core::num::{isize}::abs"]
def core.num.Isize.abs (x : Isize) : Result Isize := IScalar.abs x

/-- `abs` fails on `MIN`, where Rust overflows. -/
theorem IScalar.abs_min {ty : IScalarTy} (x : IScalar ty) (hx : x.val = IScalar.min ty) :
    IScalar.abs x = fail integerOverflow := by
  have h := tryMkOpt_eq ty |x.val|
  have hnone : tryMkOpt ty |x.val| = none := by
    split at h
    · rename_i y _; simp_all [IScalar.min]; grind
    · assumption
  simp [IScalar.abs, IScalar.tryMk, hnone, Result.ofOption]

/-- Spec theorem for `abs`: the result is the absolute value, if the input is not `MIN`. -/
theorem IScalar.abs.spec {ty : IScalarTy} (x : IScalar ty) (hx : x.val ≠ IScalar.min ty) :
    IScalar.abs x ⦃ (z : IScalar ty) => z.val = |x.val| ⦄ := by
  simp only [IScalar.abs]
  have h := tryMk_eq ty |x.val|
  have := IScalar.hBounds x
  simp [inBounds] at h
  split at h <;> simp_all [IScalar.min]; grind

iscalar
/-- `core::num::{i8,…,isize}::abs`: the absolute value, if the input is not `MIN`. -/
@[step]
theorem core.num.«%S».abs.spec (x : «%S») (hx : x.val ≠ IScalar.min IScalarTy.«%S») :
    core.num.«%S».abs x ⦃ (z : «%S») => z.val = |x.val| ⦄ :=
  IScalar.abs.spec x hx

end Aeneas.Std
