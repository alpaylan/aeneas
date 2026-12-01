module
public import Aeneas.Std.Scalar.Misc
public import Aeneas.Std.Scalar.Elab
public section

namespace Aeneas.Std

open Result Error Arith ScalarElab

/-!
# Checked Negation: Definitions
-/

/-- Model of `checked_neg` for the unsigned integers
(<https://doc.rust-lang.org/std/primitive.u32.html#method.checked_neg>): only `0` can be negated. -/
def core.num.checked_neg_UScalar {ty} (x : UScalar ty) : Option (UScalar ty) :=
  if x.val = 0 then some x else none

uscalar def «%S».checked_neg (x : «%S») : Option «%S» := core.num.checked_neg_UScalar x

/-- Model of `checked_neg` for the signed integers
(<https://doc.rust-lang.org/std/primitive.i32.html#method.checked_neg>): fails on `MIN`. -/
def core.num.checked_neg_IScalar {ty} (x : IScalar ty) : Option (IScalar ty) :=
  IScalar.tryMkOpt ty (- x.val)

iscalar def «%S».checked_neg (x : «%S») : Option «%S» := core.num.checked_neg_IScalar x

/-!
# Checked Negation: Theorems
-/

/-!
Unsigned checked neg
-/
theorem core.num.checked_neg_UScalar_spec {ty} (x : UScalar ty) :
  match core.num.checked_neg_UScalar x with
  | some z => x.val = 0 ∧ z.val = 0
  | none => x.val ≠ 0 := by
  by_cases h : x.val = 0 <;> simp [checked_neg_UScalar, h]

uscalar @[step_pure «%S».checked_neg x]
theorem «%S».checked_neg_spec (x : «%S») :
  match «%S».checked_neg x with
  | some z => x.val = 0 ∧ z.val = 0
  | none => x.val ≠ 0 := by
  have := core.num.checked_neg_UScalar_spec x
  simp_all only [«%S».checked_neg]
  cases h: core.num.checked_neg_UScalar x <;> simp_all

/-!
Signed checked neg
-/
theorem core.num.checked_neg_IScalar_spec {ty} (x : IScalar ty) :
  match core.num.checked_neg_IScalar x with
  | some z => x.val ≠ IScalar.min ty ∧ z.val = - x.val
  | none => x.val = IScalar.min ty := by
  have h := IScalar.tryMkOpt_eq ty (- x.val)
  have := x.hBounds
  simp only [checked_neg_IScalar]
  split at h <;> simp_all [IScalar.inBounds, IScalar.min] <;>
  (have : (0 : Int) < 2 ^ (ty.numBits - 1) := by simp) <;> omega

iscalar @[step_pure «%S».checked_neg x]
theorem «%S».checked_neg_spec (x : «%S») :
  match «%S».checked_neg x with
  | some z => x.val ≠ «%S».min ∧ z.val = - x.val
  | none => x.val = «%S».min := by
  have := core.num.checked_neg_IScalar_spec x
  simp_all only [«%S».checked_neg, IScalar.min, «%S».min, «%S».numBits]
  cases h: core.num.checked_neg_IScalar x <;> simp_all

end Aeneas.Std
