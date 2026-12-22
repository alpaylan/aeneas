module
public import Aeneas.Std.Float.CRSpec.Pi
public import Aeneas.Std.Float.CR.Atan
@[expose] public section

/-!
# The enclosures of `atan2` are sound

The specification is the usual real two-argument arctangent (`atan2R`): `arctan (y/x)` for
`x > 0`, shifted by `±π` for `x < 0` (towards the sign of `y`), and `±π/2` on the vertical axis.
For finite nonzero arguments this is C99's `atan2` (F.9.1.4 only adds the signed-zero and
infinity cases, which `CR/Funcs.lean` handles before any enclosure).
-/

namespace Aeneas.Std.IEEE.CR

open Ival Real

/-- The two-argument arctangent of reals. -/
noncomputable def atan2R (y x : ℝ) : ℝ :=
  if 0 < x then arctan (y / x)
  else if x < 0 then (if 0 ≤ y then arctan (y / x) + π else arctan (y / x) - π)
  else if 0 < y then π / 2 else if y < 0 then -(π / 2) else 0

/-- `arctan t = π/4 + arctan ((t - 1)/(t + 1))` for `t > -1`. -/
theorem arctan_eq_quarter_add {t : ℝ} (ht : -1 < t) :
    arctan t = π / 4 + arctan ((t - 1) / (t + 1)) := by
  have hp : 0 < t + 1 := by linarith
  have hw : 1 * ((t - 1) / (t + 1)) < 1 := by
    rw [one_mul, div_lt_one hp]; linarith
  have := arctan_add hw
  rw [arctan_one] at this
  rw [this]
  congr 1
  field_simp
  ring

theorem atanUnit_spec (prec : ℕ) {T : Ival} {t : ℝ} (hT : T.Contains t) {I : Ival}
    (h : atanUnit prec T = some I) : I.Contains (arctan t) := by
  unfold atanUnit at h
  split_ifs at h with hbad hhalf
  · exact atanSmall_spec prec hT h
  · -- `t ∈ [0, 1]`
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
    have ht0 : 0 ≤ t := le_trans (mul_nonneg (by exact_mod_cast hbad.1) (two_zpow_pos _).le) hT.1
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨W, hW, w, hw, h'⟩ := h
    simp only [Option.some.injEq] at h'
    subst h'
    have hWc := contains_div (contains_sub hT (by simpa using contains_point 1 0))
      (contains_add hT (by simpa using contains_point 1 0)) (prec + 4) hW
    have hwc := atanSmall_spec prec hWc hw
    rw [arctan_eq_quarter_add (by linarith)]
    apply contains_trim
    have hpi := contains_scale (piIval_spec (prec + 2)) (-2)
    have := contains_add hpi hwc
    convert this using 1
    rw [zpow_neg, zpow_two]; ring

theorem piQuarters_spec (s : Bool) (c : ℕ) (prec : ℕ) {I : Ival} (h : piQuarters s c prec = some I) :
    I.Contains ((if s then -1 else 1) * (c * π / 4)) := by
  unfold piQuarters at h
  cases h
  have := contains_scale (contains_mulInt (piIval_spec (prec + 4)) c) (-2)
  have h4 : (π * (c : ℤ) * 2 ^ (-2 : ℤ)) = c * π / 4 := by
    rw [zpow_neg, zpow_two]; push_cast; ring
  rw [h4] at this
  cases s
  · simpa using this
  · simpa using contains_neg this

/-- **The enclosures of `atan2` are sound** (both arguments finite and nonzero). -/
theorem atan2Enclose_spec (yz ye xz xe : ℤ) (hy : yz ≠ 0) (hx : xz ≠ 0) (prec : ℕ) {I : Ival}
    (h : atan2Enclose yz ye xz xe prec = some I) :
    I.Contains (atan2R (yz * 2 ^ ye) (xz * 2 ^ xe)) := by
  set y : ℝ := yz * 2 ^ ye
  set x : ℝ := xz * 2 ^ xe
  have pye := two_zpow_pos ye
  have pxe := two_zpow_pos xe
  have ha : (point yz.natAbs ye).Contains |y| := by
    have := contains_point (yz.natAbs : ℤ) ye
    convert this using 1
    simp only [y, abs_mul, abs_of_pos pye, Int.natCast_natAbs, Int.cast_abs]
  have hb : (point xz.natAbs xe).Contains |x| := by
    have := contains_point (xz.natAbs : ℤ) xe
    convert this using 1
    simp only [x, abs_mul, abs_of_pos pxe, Int.natCast_natAbs, Int.cast_abs]
  have hyR : y ≠ 0 := mul_ne_zero (by exact_mod_cast hy) pye.ne'
  have hxR : x ≠ 0 := mul_ne_zero (by exact_mod_cast hx) pxe.ne'
  have hay : 0 < |y| := abs_pos.mpr hyR
  have hax : 0 < |x| := abs_pos.mpr hxR
  unfold atan2Enclose at h
  obtain ⟨θ₀, hθ, rfl⟩ := Option.map_eq_some_iff.mp h
  -- θ₀ encloses `arctan (|y| / |x|)` in both branches
  have hθ₀ : θ₀.Contains (arctan (|y| / |x|)) := by
    unfold atanRatio at hθ
    split_ifs at hθ with hle
    · obtain ⟨T, hT, hu⟩ := Option.bind_eq_some_iff.mp hθ
      exact atanUnit_spec _ (contains_div ha hb _ hT) hu
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hθ
      obtain ⟨T, hT, ht⟩ := Option.bind_eq_some_iff.mp ht
      have := contains_sub (contains_scale (piIval_spec (prec + 4)) (-1))
        (atanUnit_spec _ (contains_div hb ha _ hT) ht)
      rw [show |y| / |x| = (|x| / |y|)⁻¹ by rw [inv_div], arctan_inv_of_pos (by positivity)]
      convert this using 1
      rw [zpow_neg_one]; ring
  have hθ' : (if 0 < xz then θ₀ else (piIval (prec + 4)).sub θ₀).Contains
      (if 0 < x then arctan (|y| / |x|) else π - arctan (|y| / |x|)) := by
    have hxpos : (0 < x) ↔ 0 < xz := by
      constructor
      · intro h; by_contra h'; push Not at h'
        have : (xz : ℝ) ≤ 0 := by exact_mod_cast h'
        nlinarith
      · intro h; exact mul_pos (by exact_mod_cast h) pxe
    by_cases hxz : 0 < xz
    · rw [ite_eq_left hxz, ite_eq_left (hxpos.mpr hxz)]; exact hθ₀
    · rw [ite_eq_right hxz, ite_eq_right (fun h => hxz (hxpos.mp h))]
      exact contains_sub (piIval_spec _) hθ₀
  dsimp only
  apply contains_trim
  have hyneg : (y < 0) ↔ yz < 0 := by
    constructor
    · intro h; by_contra h'; push Not at h'
      have : (0 : ℝ) ≤ yz := by exact_mod_cast h'
      nlinarith
    · intro h; exact mul_neg_of_neg_of_pos (by exact_mod_cast h) pye
  -- the value: `atan2R y x` is `±(θ for |y|)`
  have hval : atan2R y x = (if yz < 0 then -1 else 1) *
      (if 0 < x then arctan (|y| / |x|) else π - arctan (|y| / |x|)) := by
    unfold atan2R
    rcases lt_or_gt_of_ne hxR with hxn | hxp
    · have hnx : ¬ 0 < x := not_lt.mpr hxn.le
      rw [ite_eq_right hnx, ite_eq_left hxn, ite_eq_right hnx]
      by_cases hyz : yz < 0
      · have hyn : y < 0 := hyneg.mpr hyz
        rw [ite_eq_right (not_le.mpr hyn), ite_eq_left hyz, abs_of_neg hyn, abs_of_neg hxn, neg_div_neg_eq]
        ring
      · have hyp : 0 < y := lt_of_le_of_ne (not_lt.mp (fun h => hyz (hyneg.mp h))) (Ne.symm hyR)
        rw [ite_eq_left hyp.le, ite_eq_right hyz, abs_of_pos hyp, abs_of_neg hxn, div_neg, arctan_neg]
        ring
    · rw [ite_eq_left hxp, ite_eq_left hxp]
      by_cases hyz : yz < 0
      · have hyn : y < 0 := hyneg.mpr hyz
        rw [ite_eq_left hyz, abs_of_neg hyn, abs_of_pos hxp, neg_div, arctan_neg]; ring
      · have hyp : 0 < y := lt_of_le_of_ne (not_lt.mp (fun h => hyz (hyneg.mp h))) (Ne.symm hyR)
        rw [ite_eq_right hyz, abs_of_pos hyp, abs_of_pos hxp]; ring
  rw [hval]
  by_cases hyz : yz < 0
  · rw [ite_eq_left hyz, ite_eq_left hyz, neg_one_mul]; exact contains_neg hθ'
  · rw [ite_eq_right hyz, ite_eq_right hyz, one_mul]; exact hθ'

end Aeneas.Std.IEEE.CR
