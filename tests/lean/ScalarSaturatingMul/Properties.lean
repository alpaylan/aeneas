module
public import Aeneas
public import ScalarSaturatingMul.ScalarSaturatingMul
public section

open Aeneas Aeneas.Std Result

/-! Proofs for `saturating_mul`: the product, clamped to the bounds of the type. -/

namespace scalar_saturating_mul

theorem i128_saturating_mul_spec (x y : Std.I128) :
    i128_saturating_mul x y ⦃ z =>
      z.val = max (IScalar.min .I128) (min (IScalar.max .I128) (x.val * y.val)) ⦄ := by
  unfold i128_saturating_mul
  simp

theorem u8_saturating_mul_spec (x y : Std.U8) :
    u8_saturating_mul x y ⦃ z => z.val = min (UScalar.max .U8) (x.val * y.val) ⦄ := by
  unfold u8_saturating_mul
  simp

end scalar_saturating_mul
