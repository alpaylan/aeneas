module
public import Aeneas
public import ScalarAbs.ScalarAbs
public section

open Aeneas Aeneas.Std Result

/-! Proofs for `abs`: it returns the absolute value, and fails on `MIN`. -/

namespace scalar_abs

theorem i32_abs_spec (x : Std.I32) (hx : x.val ≠ IScalar.min .I32) :
    i32_abs x ⦃ z => z.val = |x.val| ⦄ := by
  unfold i32_abs
  step*

theorem i128_abs_spec (x : Std.I128) (hx : x.val ≠ IScalar.min .I128) :
    i128_abs x ⦃ z => z.val = |x.val| ⦄ := by
  unfold i128_abs
  step*

/-- `i32::MIN.abs()` overflows in Rust. -/
theorem i32_abs_min : i32_abs core.num.I32.MIN = fail .integerOverflow := by
  unfold i32_abs core.num.I32.abs
  apply IScalar.abs_min
  simp [I32.rMin, I32.min_eq]

end scalar_abs
