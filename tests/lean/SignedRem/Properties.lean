module
public import Aeneas
public import SignedRem.SignedRem
public section

open Aeneas Aeneas.Std Result

/-! Proofs for the signed remainder: like the division, it fails on `MIN % -1`. -/

namespace signed_rem

theorem i32_rem_spec (x y : Std.I32) (hnz : y.val ≠ 0)
    (hNoOverflow : ¬ (x.val = I32.min ∧ y.val = -1)) :
    i32_rem x y ⦃ z => z.val = Int.tmod x.val y.val ⦄ := by
  unfold i32_rem
  step*

/-- `i32::MIN % -1` panics in Rust (overflow), even though `Int.tmod MIN (-1) = 0`. -/
theorem i32_rem_min_neg_one :
    i32_rem core.num.I32.MIN (-1)#i32 = fail .integerOverflow := by
  simp [i32_rem, HMod.hMod, IScalar.rem, I32.rMin, I32.min_eq]

theorem i8_rem_min_neg_one :
    i8_rem core.num.I8.MIN (-1)#i8 = fail .integerOverflow := by
  simp [i8_rem, HMod.hMod, IScalar.rem, I8.rMin, I8.min_eq]

end signed_rem
