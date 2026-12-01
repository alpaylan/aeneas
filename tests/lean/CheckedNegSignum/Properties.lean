module
public import Aeneas
public import CheckedNegSignum.CheckedNegSignum
public section

open Aeneas Aeneas.Std Result

/-! Proofs for the `checked_neg` and `signum` examples. -/

namespace checked_neg_signum

/-- `i32::checked_neg` fails exactly on `MIN`. -/
theorem i32_checked_neg_spec (x : Std.I32) :
    i32_checked_neg x ⦃ o => match o with
      | some z => x.val ≠ I32.min ∧ z.val = - x.val
      | none => x.val = I32.min ⦄ := by
  unfold i32_checked_neg
  step*
  exact I32.checked_neg_spec x

/-- `u32::checked_neg` only succeeds on `0`. -/
theorem u32_checked_neg_spec (x : Std.U32) :
    u32_checked_neg x ⦃ o => match o with
      | some z => x.val = 0 ∧ z.val = 0
      | none => x.val ≠ 0 ⦄ := by
  unfold u32_checked_neg
  step*
  exact U32.checked_neg_spec x

theorem i32_signum_spec (x : Std.I32) :
    i32_signum x ⦃ y => y.val = x.val.sign ⦄ := by
  unfold i32_signum
  step*

theorem i8_signum_spec (x : Std.I8) :
    i8_signum x ⦃ y => y.val = x.val.sign ⦄ := by
  unfold i8_signum
  step*

end checked_neg_signum
