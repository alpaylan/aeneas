module
public import Aeneas
public import ScalarAbsVariants.ScalarAbsVariants
public section

open Aeneas Aeneas.Std Result

/-! Proofs for `checked_abs`, `wrapping_abs` and `saturating_abs`: they compute the absolute
value, and on `MIN` they return `none`, `MIN` and `MAX`. -/

namespace scalar_abs_variants

theorem i32_checked_abs_spec (x : Std.I32) :
    i32_checked_abs x ⦃ o => match o with
      | some z => x.val ≠ IScalar.min .I32 ∧ z.val = |x.val|
      | none => x.val = IScalar.min .I32 ⦄ := by
  unfold i32_checked_abs
  step*
  exact core.num.I32.checked_abs_spec x

theorem i32_wrapping_abs_spec (x : Std.I32) :
    i32_wrapping_abs x ⦃ z => z.val = if x.val = IScalar.min .I32 then IScalar.min .I32 else |x.val| ⦄ := by
  unfold i32_wrapping_abs
  step*
  exact core.num.I32.wrapping_abs_val_eq x

theorem i32_saturating_abs_spec (x : Std.I32) :
    i32_saturating_abs x ⦃ z => z.val = Min.min (IScalar.max .I32) |x.val| ⦄ := by
  unfold i32_saturating_abs
  step*
  simp

/-- `i32::MIN.checked_abs()` is `None`. -/
theorem i32_checked_abs_min : i32_checked_abs core.num.I32.MIN = ok none := by
  unfold i32_checked_abs
  have := core.num.I32.checked_abs_spec core.num.I32.MIN
  split at this
  · simp_all [I32.rMin, I32.min_eq]
  · simp_all

/-- `i8::MIN.wrapping_abs()` is `MIN`. -/
theorem i8_wrapping_abs_min : (core.num.I8.wrapping_abs core.num.I8.MIN).val = -128 := by
  rw [core.num.I8.wrapping_abs_val_eq]
  simp [I8.rMin, I8.min_eq]

/-- `i128::MIN.saturating_abs()` is `MAX`. -/
theorem i128_saturating_abs_min :
    (core.num.I128.saturating_abs core.num.I128.MIN).val = 2^127 - 1 := by
  simp [I128.rMin, I128.max_eq]

end scalar_abs_variants
