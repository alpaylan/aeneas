module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Elab
public section

namespace Aeneas.Std

open Result Error ScalarElab

/-!
# Saturating Operations
-/

/-!
Saturating add: unsigned
-/
def UScalar.saturating_add {ty : UScalarTy} (x y : UScalar ty) : UScalar ty :=
  ⟨ BitVec.ofNat _ (Min.min (UScalar.max ty) (x.val + y.val)) ⟩

/- [core::num::{u8}::saturating_add] -/
uscalar def core.num.«%S».saturating_add := @UScalar.saturating_add UScalarTy.«%S»

/-!
Saturating add: signed
-/
def IScalar.saturating_add {ty : IScalarTy} (x y : IScalar ty) : IScalar ty :=
  ⟨ BitVec.ofInt _ (Max.max (IScalar.min ty) (Min.min (IScalar.max ty) (x.val + y.val))) ⟩

/- [core::num::{i8}::saturating_add] -/
iscalar def core.num.«%S».saturating_add := @IScalar.saturating_add IScalarTy.«%S»

/-!
Saturating sub: unsigned
-/
def UScalar.saturating_sub {ty : UScalarTy} (x y : UScalar ty) : UScalar ty :=
  ⟨ BitVec.ofNat _ (Max.max 0 (x.val - y.val)) ⟩

/- [core::num::{u8}::saturating_sub] -/
uscalar def core.num.«%S».saturating_sub := @UScalar.saturating_sub UScalarTy.«%S»

/-!
Saturating sub: signed
-/
def IScalar.saturating_sub {ty : IScalarTy} (x y : IScalar ty) : IScalar ty :=
  ⟨ BitVec.ofInt _ (Max.max (IScalar.min ty) (Min.min (IScalar.max ty) (x.val - y.val))) ⟩

/- [core::num::{i8}::saturating_sub] -/
iscalar def core.num.«%S».saturating_sub := @IScalar.saturating_sub IScalarTy.«%S»

/-!
Saturating mul: unsigned
-/
def UScalar.saturating_mul {ty : UScalarTy} (x y : UScalar ty) : UScalar ty :=
  ⟨ BitVec.ofNat _ (Min.min (UScalar.max ty) (x.val * y.val)) ⟩

/- [core::num::{u8}::saturating_mul] -/
uscalar def core.num.«%S».saturating_mul := @UScalar.saturating_mul UScalarTy.«%S»

/-!
Saturating mul: signed
-/
def IScalar.saturating_mul {ty : IScalarTy} (x y : IScalar ty) : IScalar ty :=
  ⟨ BitVec.ofInt _ (Max.max (IScalar.min ty) (Min.min (IScalar.max ty) (x.val * y.val))) ⟩

/- [core::num::{i8}::saturating_mul] -/
iscalar def core.num.«%S».saturating_mul := @IScalar.saturating_mul IScalarTy.«%S»

@[simp] theorem UScalar.saturating_mul_val_eq {ty : UScalarTy} (x y : UScalar ty) :
  (UScalar.saturating_mul x y).val = Min.min (UScalar.max ty) (x.val * y.val) := by
  have : Min.min (UScalar.max ty) (x.val * y.val) < 2^ty.numBits := by
    have := UScalar.max_def ty; have := ty.numBits_nonzero
    have : 0 < 2^ty.numBits := by simp
    omega
  simp only [saturating_mul, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt this

@[simp] theorem IScalar.saturating_mul_val_eq {ty : IScalarTy} (x y : IScalar ty) :
  (IScalar.saturating_mul x y).val =
    Max.max (IScalar.min ty) (Min.min (IScalar.max ty) (x.val * y.val)) := by
  have hmin := IScalar.min_def ty; have hmax := IScalar.max_def ty
  have : (0 : Int) < 2^(ty.numBits - 1) := by simp
  simp only [saturating_mul, IScalar.val]
  apply BitVec.toInt_ofInt_eq_self (by have := ty.numBits_nonzero; omega) <;> omega

uscalar @[simp] theorem core.num.«%S».saturating_mul_val_eq (x y : «%S») :
  (core.num.«%S».saturating_mul x y).val = Min.min (UScalar.max UScalarTy.«%S») (x.val * y.val) :=
  UScalar.saturating_mul_val_eq x y

iscalar @[simp] theorem core.num.«%S».saturating_mul_val_eq (x y : «%S») :
  (core.num.«%S».saturating_mul x y).val =
    Max.max (IScalar.min IScalarTy.«%S») (Min.min (IScalar.max IScalarTy.«%S») (x.val * y.val)) :=
  IScalar.saturating_mul_val_eq x y

end Aeneas.Std
