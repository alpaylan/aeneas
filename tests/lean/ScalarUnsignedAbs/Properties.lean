module
public import Aeneas
public import ScalarUnsignedAbs.ScalarUnsignedAbs
public section

open Aeneas Aeneas.Std Result

/-! Proofs for `unsigned_abs`: it returns the absolute value and never fails. -/

namespace scalar_unsigned_abs

theorem i32_unsigned_abs_spec (x : Std.I32) :
    i32_unsigned_abs x ⦃ z => z.val = x.val.natAbs ⦄ := by
  unfold i32_unsigned_abs
  step*
  simp

theorem isize_unsigned_abs_spec (x : Std.Isize) :
    isize_unsigned_abs x ⦃ z => (z.val : Int) = |x.val| ⦄ := by
  unfold isize_unsigned_abs
  step*
  simp

/-- `i8::MIN.unsigned_abs()` is `128`. -/
theorem i8_unsigned_abs_min : i8_unsigned_abs core.num.I8.MIN ⦃ z => z.val = 128 ⦄ := by
  unfold i8_unsigned_abs
  step*
  simp [I8.rMin]

end scalar_unsigned_abs
