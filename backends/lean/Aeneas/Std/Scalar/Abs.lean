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

/-! ## `{i8,i16,...}::checked_abs`, `wrapping_abs`, `saturating_abs`

Models of <https://doc.rust-lang.org/std/primitive.i32.html#method.checked_abs> (`None` on `MIN`),
<https://doc.rust-lang.org/std/primitive.i32.html#method.wrapping_abs> (`MIN` on `MIN`) and
<https://doc.rust-lang.org/std/primitive.i32.html#method.saturating_abs> (`MAX` on `MIN`). -/

@[expose] def IScalar.checked_abs {ty : IScalarTy} (x : IScalar ty) : Option (IScalar ty) :=
  IScalar.tryMkOpt ty |x.val|

@[expose] def IScalar.wrapping_abs {ty : IScalarTy} (x : IScalar ty) : IScalar ty :=
  ⟨ BitVec.ofInt _ |x.val| ⟩

@[expose] def IScalar.saturating_abs {ty : IScalarTy} (x : IScalar ty) : IScalar ty :=
  ⟨ BitVec.ofInt _ (Min.min (IScalar.max ty) |x.val|) ⟩

@[expose, rust_fun "core::num::{i8}::checked_abs" -canFail]
def core.num.I8.checked_abs (x : I8) : Option I8 := IScalar.checked_abs x

@[expose, rust_fun "core::num::{i16}::checked_abs" -canFail]
def core.num.I16.checked_abs (x : I16) : Option I16 := IScalar.checked_abs x

@[expose, rust_fun "core::num::{i32}::checked_abs" -canFail]
def core.num.I32.checked_abs (x : I32) : Option I32 := IScalar.checked_abs x

@[expose, rust_fun "core::num::{i64}::checked_abs" -canFail]
def core.num.I64.checked_abs (x : I64) : Option I64 := IScalar.checked_abs x

@[expose, rust_fun "core::num::{i128}::checked_abs" -canFail]
def core.num.I128.checked_abs (x : I128) : Option I128 := IScalar.checked_abs x

@[expose, rust_fun "core::num::{isize}::checked_abs" -canFail]
def core.num.Isize.checked_abs (x : Isize) : Option Isize := IScalar.checked_abs x

@[expose, rust_fun "core::num::{i8}::wrapping_abs" -canFail]
def core.num.I8.wrapping_abs (x : I8) : I8 := IScalar.wrapping_abs x

@[expose, rust_fun "core::num::{i16}::wrapping_abs" -canFail]
def core.num.I16.wrapping_abs (x : I16) : I16 := IScalar.wrapping_abs x

@[expose, rust_fun "core::num::{i32}::wrapping_abs" -canFail]
def core.num.I32.wrapping_abs (x : I32) : I32 := IScalar.wrapping_abs x

@[expose, rust_fun "core::num::{i64}::wrapping_abs" -canFail]
def core.num.I64.wrapping_abs (x : I64) : I64 := IScalar.wrapping_abs x

@[expose, rust_fun "core::num::{i128}::wrapping_abs" -canFail]
def core.num.I128.wrapping_abs (x : I128) : I128 := IScalar.wrapping_abs x

@[expose, rust_fun "core::num::{isize}::wrapping_abs" -canFail]
def core.num.Isize.wrapping_abs (x : Isize) : Isize := IScalar.wrapping_abs x

@[expose, rust_fun "core::num::{i8}::saturating_abs" -canFail]
def core.num.I8.saturating_abs (x : I8) : I8 := IScalar.saturating_abs x

@[expose, rust_fun "core::num::{i16}::saturating_abs" -canFail]
def core.num.I16.saturating_abs (x : I16) : I16 := IScalar.saturating_abs x

@[expose, rust_fun "core::num::{i32}::saturating_abs" -canFail]
def core.num.I32.saturating_abs (x : I32) : I32 := IScalar.saturating_abs x

@[expose, rust_fun "core::num::{i64}::saturating_abs" -canFail]
def core.num.I64.saturating_abs (x : I64) : I64 := IScalar.saturating_abs x

@[expose, rust_fun "core::num::{i128}::saturating_abs" -canFail]
def core.num.I128.saturating_abs (x : I128) : I128 := IScalar.saturating_abs x

@[expose, rust_fun "core::num::{isize}::saturating_abs" -canFail]
def core.num.Isize.saturating_abs (x : Isize) : Isize := IScalar.saturating_abs x

/-- Spec theorem for `checked_abs`: `none` exactly on `MIN`, otherwise the absolute value. -/
theorem IScalar.checked_abs_spec {ty : IScalarTy} (x : IScalar ty) :
  match IScalar.checked_abs x with
  | some z => x.val ≠ IScalar.min ty ∧ z.val = |x.val|
  | none => x.val = IScalar.min ty := by
  have h := IScalar.tryMkOpt_eq ty |x.val|
  have := x.hBounds
  have : (0 : Int) < 2 ^ (ty.numBits - 1) := by simp
  simp only [checked_abs]
  split at h <;> simp_all [IScalar.inBounds, IScalar.min] <;> grind

/-- `wrapping_abs` is the absolute value, except on `MIN`, which it maps to `MIN`. -/
theorem IScalar.wrapping_abs_val_eq {ty : IScalarTy} (x : IScalar ty) :
  (IScalar.wrapping_abs x).val = if x.val = IScalar.min ty then IScalar.min ty else |x.val| := by
  have := x.hBounds
  have hmin := IScalar.min_def ty
  have : (0 : Int) < 2^(ty.numBits - 1) := by simp
  have hn := ty.numBits_nonzero
  simp only [wrapping_abs, IScalar.val]
  split
  · rename_i h
    have h' : |x.bv.toInt| = 2^(ty.numBits - 1) := by grind
    rw [h', BitVec.toInt_ofInt, hmin]
    have h2 : (2 : Nat)^ty.numBits = 2 * 2^(ty.numBits - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [h2, Int.bmod]
    push_cast
    have h3 : (0 : Int) < (2 : Int)^(ty.numBits - 1) := by simp
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega
  · apply BitVec.toInt_ofInt_eq_self (by omega) <;> grind

/-- `saturating_abs` is the absolute value, clamped to `MAX` (on `MIN`). -/
@[simp] theorem IScalar.saturating_abs_val_eq {ty : IScalarTy} (x : IScalar ty) :
  (IScalar.saturating_abs x).val = Min.min (IScalar.max ty) |x.val| := by
  have hmin := IScalar.min_def ty; have hmax := IScalar.max_def ty
  have : (0 : Int) < 2^(ty.numBits - 1) := by simp
  simp only [saturating_abs, IScalar.val]
  apply BitVec.toInt_ofInt_eq_self (by have := ty.numBits_nonzero; omega) <;> grind

iscalar
/-- `core::num::{i8,…,isize}::checked_abs`: `none` exactly on `MIN`. -/
@[step_pure core.num.«%S».checked_abs x]
theorem core.num.«%S».checked_abs_spec (x : «%S») :
  match core.num.«%S».checked_abs x with
  | some z => x.val ≠ IScalar.min IScalarTy.«%S» ∧ z.val = |x.val|
  | none => x.val = IScalar.min IScalarTy.«%S» := by
  have := IScalar.checked_abs_spec x
  simp_all only [core.num.«%S».checked_abs]
  cases h : IScalar.checked_abs x <;> simp_all

iscalar
/-- `core::num::{i8,…,isize}::wrapping_abs`: `MIN` on `MIN`, otherwise the absolute value. -/
@[step_pure core.num.«%S».wrapping_abs x]
theorem core.num.«%S».wrapping_abs_val_eq (x : «%S») :
  (core.num.«%S».wrapping_abs x).val =
    if x.val = IScalar.min IScalarTy.«%S» then IScalar.min IScalarTy.«%S» else |x.val| :=
  IScalar.wrapping_abs_val_eq x

iscalar
/-- `core::num::{i8,…,isize}::saturating_abs`: `MAX` on `MIN`, otherwise the absolute value. -/
@[simp, step_pure core.num.«%S».saturating_abs x]
theorem core.num.«%S».saturating_abs_val_eq (x : «%S») :
  (core.num.«%S».saturating_abs x).val = Min.min (IScalar.max IScalarTy.«%S») |x.val| :=
  IScalar.saturating_abs_val_eq x

/-! ## `{i8,i16,...}::unsigned_abs`

Model of <https://doc.rust-lang.org/std/primitive.i32.html#method.unsigned_abs>: the absolute
value, as an unsigned integer of the same size. It never overflows (`MIN.unsigned_abs()` is
`2^(n-1)`). The definitions are those of upstream PR #1553 (Cezar Andrici), plus `isize`. -/

@[expose, rust_fun "core::num::{i8}::unsigned_abs" -canFail]
def core.num.I8.unsigned_abs (x : I8) : U8 := ⟨ BitVec.ofNat _ x.val.natAbs ⟩

@[expose, rust_fun "core::num::{i16}::unsigned_abs" -canFail]
def core.num.I16.unsigned_abs (x : I16) : U16 := ⟨ BitVec.ofNat _ x.val.natAbs ⟩

@[expose, rust_fun "core::num::{i32}::unsigned_abs" -canFail]
def core.num.I32.unsigned_abs (x : I32) : U32 := ⟨ BitVec.ofNat _ x.val.natAbs ⟩

@[expose, rust_fun "core::num::{i64}::unsigned_abs" -canFail]
def core.num.I64.unsigned_abs (x : I64) : U64 := ⟨ BitVec.ofNat _ x.val.natAbs ⟩

@[expose, rust_fun "core::num::{i128}::unsigned_abs" -canFail]
def core.num.I128.unsigned_abs (x : I128) : U128 := ⟨ BitVec.ofNat _ x.val.natAbs ⟩

@[expose, rust_fun "core::num::{isize}::unsigned_abs" -canFail]
def core.num.Isize.unsigned_abs (x : Isize) : Usize := ⟨ BitVec.ofNat _ x.val.natAbs ⟩

theorem IScalar.natAbs_lt {ty : IScalarTy} (x : IScalar ty) : x.val.natAbs < 2^ty.numBits := by
  have := x.hBounds
  have : (2 : Int)^ty.numBits = 2 * 2^(ty.numBits - 1) := by
    have := ty.numBits_nonzero
    rw [← Int.pow_succ']; congr 1; omega
  have : (0 : Int) < 2^(ty.numBits - 1) := by simp
  zify
  rw [abs_lt]
  omega

/-! `unsigned_abs` is the absolute value (as a natural number). -/

@[simp, step_pure core.num.I8.unsigned_abs x]
theorem core.num.I8.unsigned_abs_val_eq (x : I8) :
  (core.num.I8.unsigned_abs x).val = x.val.natAbs :=
  Nat.mod_eq_of_lt (IScalar.natAbs_lt x)

@[simp, step_pure core.num.I16.unsigned_abs x]
theorem core.num.I16.unsigned_abs_val_eq (x : I16) :
  (core.num.I16.unsigned_abs x).val = x.val.natAbs :=
  Nat.mod_eq_of_lt (IScalar.natAbs_lt x)

@[simp, step_pure core.num.I32.unsigned_abs x]
theorem core.num.I32.unsigned_abs_val_eq (x : I32) :
  (core.num.I32.unsigned_abs x).val = x.val.natAbs :=
  Nat.mod_eq_of_lt (IScalar.natAbs_lt x)

@[simp, step_pure core.num.I64.unsigned_abs x]
theorem core.num.I64.unsigned_abs_val_eq (x : I64) :
  (core.num.I64.unsigned_abs x).val = x.val.natAbs :=
  Nat.mod_eq_of_lt (IScalar.natAbs_lt x)

@[simp, step_pure core.num.I128.unsigned_abs x]
theorem core.num.I128.unsigned_abs_val_eq (x : I128) :
  (core.num.I128.unsigned_abs x).val = x.val.natAbs :=
  Nat.mod_eq_of_lt (IScalar.natAbs_lt x)

@[simp, step_pure core.num.Isize.unsigned_abs x]
theorem core.num.Isize.unsigned_abs_val_eq (x : Isize) :
  (core.num.Isize.unsigned_abs x).val = x.val.natAbs :=
  Nat.mod_eq_of_lt (IScalar.natAbs_lt x)

end Aeneas.Std
