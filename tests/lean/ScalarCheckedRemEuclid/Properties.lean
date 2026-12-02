module
public import Aeneas
public import ScalarCheckedRemEuclid.ScalarCheckedRemEuclid
public section

open Aeneas Aeneas.Std Result

/-! Proofs for `checked_rem_euclid`: `none` exactly on a zero divisor and on `MIN, -1`,
otherwise the nonnegative remainder. -/

namespace scalar_checked_rem_euclid

theorem i32_checked_rem_euclid_spec (x y : Std.I32) :
    i32_checked_rem_euclid x y ⦃ o => match o with
      | some z => y.val ≠ 0 ∧ ¬ (x.val = IScalar.min .I32 ∧ y.val = -1) ∧ z.val = x.val % y.val
      | none => y.val = 0 ∨ (x.val = IScalar.min .I32 ∧ y.val = -1) ⦄ := by
  unfold i32_checked_rem_euclid
  step*
  exact core.num.I32.checked_rem_euclid_spec x y

/-- The result is nonnegative and below `|y|`. -/
theorem i32_checked_rem_euclid_bounds (x y : Std.I32) :
    i32_checked_rem_euclid x y ⦃ o => ∀ z, o = some z → 0 ≤ z.val ∧ z.val < |y.val| ⦄ := by
  unfold i32_checked_rem_euclid
  step*
  have h := core.num.I32.checked_rem_euclid_spec x y
  intro z hz
  rw [hz] at h
  obtain ⟨hy, _, hz⟩ := h
  rw [hz]
  refine ⟨Int.emod_nonneg _ hy, ?_⟩
  rw [Int.abs_eq_natAbs]
  exact Int.emod_lt _ hy

theorem u64_checked_rem_euclid_spec (x y : Std.U64) :
    u64_checked_rem_euclid x y ⦃ o => match o with
      | some z => y.val ≠ 0 ∧ z.val = x.val % y.val
      | none => y.val = 0 ⦄ := by
  unfold u64_checked_rem_euclid
  step*
  exact core.num.U64.checked_rem_euclid_spec x y

/-- `i8::MIN.checked_rem_euclid(-1)` is `None` (Rust's `rem_euclid` panics there). -/
theorem i8_checked_rem_euclid_min_neg_one :
    i8_checked_rem_euclid core.num.I8.MIN (-1)#i8 = ok none := by
  unfold i8_checked_rem_euclid core.num.I8.checked_rem_euclid IScalar.checked_rem_euclid
  simp [I8.rMin, I8.min_eq]

end scalar_checked_rem_euclid
