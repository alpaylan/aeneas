module
public import Aeneas
public import ScalarRemEuclid.ScalarRemEuclid
public section

open Aeneas Aeneas.Std Result

/-! Proofs for `rem_euclid`: the result is `Int.emod`, it is nonnegative, and the function fails
on a zero divisor and on `MIN, -1`. -/

namespace scalar_rem_euclid

theorem i32_rem_euclid_spec (x y : Std.I32) (hy : y.val ≠ 0)
    (hNoOverflow : ¬ (x.val = IScalar.min .I32 ∧ y.val = -1)) :
    i32_rem_euclid x y ⦃ z => z.val = x.val % y.val ∧ 0 ≤ z.val ∧ z.val < |y.val| ⦄ := by
  have h0 := Int.emod_nonneg x.val hy
  have h1 := Int.emod_lt x.val hy
  unfold i32_rem_euclid
  step*

theorem u64_rem_euclid_spec (x y : Std.U64) (hy : y.val ≠ 0) :
    u64_rem_euclid x y ⦃ z => z.val = x.val % y.val ⦄ := by
  unfold u64_rem_euclid
  step*

/-- `i32::MIN.rem_euclid(-1)` panics in Rust (overflow). -/
theorem i32_rem_euclid_min_neg_one :
    i32_rem_euclid core.num.I32.MIN (-1)#i32 = fail .integerOverflow := by
  unfold i32_rem_euclid core.num.I32.rem_euclid
  apply IScalar.rem_euclid_overflow <;> simp [I32.rMin, I32.min_eq]

theorem i32_rem_euclid_zero (x : Std.I32) :
    i32_rem_euclid x 0#i32 = fail .divisionByZero := by
  unfold i32_rem_euclid core.num.I32.rem_euclid
  apply IScalar.rem_euclid_zero; simp

end scalar_rem_euclid
