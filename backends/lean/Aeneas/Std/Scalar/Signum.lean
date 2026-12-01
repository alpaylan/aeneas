module
public import Aeneas.Std.Scalar.Misc
public import Aeneas.Std.Scalar.Elab
public section

namespace Aeneas.Std

open Result Error Arith ScalarElab

/-!
# Signum
-/

theorem IScalar.sign_inBounds {ty : IScalarTy} (x : Int) :
  -2^(ty.numBits-1) ≤ x.sign ∧ x.sign < 2^(ty.numBits - 1) := by
  have : (1 : Int) < 2^(ty.numBits - 1) := by
    cases ty <;> simp [IScalarTy.numBits]
    cases System.Platform.numBits_eq <;> simp_all
  have := Int.sign_trichotomy x
  omega

/-- Model of `signum` (<https://doc.rust-lang.org/std/primitive.i32.html#method.signum>). -/
@[expose] def IScalar.signum {ty} (x : IScalar ty) : IScalar ty :=
  IScalar.ofIntCore x.val.sign (IScalar.sign_inBounds x.val)

/- [core::num::{_}::signum] -/
iscalar @[expose, step_pure_def]
def core.num.«%S».signum : «%S» → «%S» := @IScalar.signum IScalarTy.«%S»

@[simp] theorem IScalar.signum_val_eq {ty} (x : IScalar ty) :
  (signum x).val = x.val.sign := by
  simp only [signum, IScalar.ofInt_val_eq]

iscalar @[simp, grind =, agrind =] theorem core.num.«%S».signum_val_eq (x : «%S») :
  (core.num.«%S».signum x).val = x.val.sign :=
  IScalar.signum_val_eq x

end Aeneas.Std
