module
public import Aeneas.Std.Float.CRSpec.Pi
public import Aeneas.Std.Float.CR.Trig
@[expose] public section

/-!
# The enclosures of `sin` and `cos` are sound

`trigEnclose_spec`: every enclosure `trigEnclose f z E prec` contains `sin x` (or `cos x`) for
`x = z · 2^E`. The pieces: the reduction encloses `r = x - k·π/2` for the `k` it returns
(whatever `k` is), the series enclose `sin r` and `cos r` for `|r| ≤ 1`, and the quadrant
identities `sin (r + k·π/2) ∈ {sin r, cos r, -sin r, -cos r}`.
-/

namespace Aeneas.Std.IEEE.CR

open Ival Real

theorem sinSmall_spec (prec : ℕ) {R : Ival} {r : ℝ} (hR : R.Contains r) (hr : r ^ 2 ≤ 6) :
    (sinSmall prec R).Contains (sin r) := by
  rw [sin_eq_series]
  exact contains_trim (contains_mul hR
    (sinSeries.enclose_spec prec (contains_sq hR) (sinSeries_valid (by positivity) hr))) prec

theorem cosSmall_spec (prec : ℕ) {R : Ival} {r : ℝ} (hR : R.Contains r) (hr : r ^ 2 ≤ 2) :
    (cosSmall prec R).Contains (cos r) := by
  rw [cos_eq_series]
  exact contains_trim (cosSeries.enclose_spec prec (contains_sq hR) (cosSeries_valid (by positivity) hr))
    prec

/-- The reduction encloses `x - k · π/2` for the `k` it returns. -/
theorem reduceHalfPi_spec (prec : ℕ) (z E : ℤ) :
    (reduceHalfPi prec z E).2.Contains (z * 2 ^ E - (reduceHalfPi prec z E).1 * (π / 2)) := by
  unfold reduceHalfPi
  dsimp only
  split
  · simpa using contains_point z E
  · have hp := contains_scale (piIval_spec (prec + (ilog2 z + E + 3).toNat)) (-1)
    have hm := contains_mulInt hp (roundQuot z E
      ((piIval (prec + (ilog2 z + E + 3).toNat)).scale (-1)).lo
      ((piIval (prec + (ilog2 z + E + 3).toNat)).scale (-1)).ex)
    have := contains_sub (contains_point z E) hm
    convert this using 1
    rw [zpow_neg_one]; ring

theorem absLeOne_spec {R : Ival} {r : ℝ} (hR : R.Contains r) (h : R.absLeOne = true) :
    r ^ 2 ≤ 1 := by
  unfold Ival.absLeOne at h
  rw [Bool.and_eq_true] at h
  have h1 := le_of_leDyadic hR h.1
  have h2 := ge_of_geDyadic hR h.2
  norm_num at h1 h2
  nlinarith

/-- The value of `sin (r + q · π/2)` for `q ∈ {0, 1, 2, 3}`, as `trigEnclose` picks it. -/
noncomputable def quadrant (q : ℤ) (r : ℝ) : ℝ :=
  if q = 0 then sin r else if q = 1 then cos r else if q = 2 then -sin r else -cos r

theorem sin_add_mul_half_pi (r : ℝ) (k : ℤ) : sin (r + k * (π / 2)) = quadrant (k % 4) r := by
  have hk : (k : ℝ) = (k % 4 : ℤ) + (k / 4 : ℤ) * 4 := by
    have := Int.emod_add_mul_ediv k 4
    have h : (k : ℝ) = ((k % 4 + 4 * (k / 4) : ℤ) : ℝ) := by rw [this]
    rw [h]; push_cast; ring
  have hsplit : r + k * (π / 2) = (r + ((k % 4 : ℤ) : ℝ) * (π / 2)) + ((k / 4 : ℤ) : ℝ) * (2 * π) := by
    rw [hk]; ring
  rw [hsplit, sin_add_int_mul_two_pi]
  have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> simp only [quadrant] <;> norm_num
  · rw [sin_add_pi_div_two]
  · rw [show r + 2 * (π / 2) = r + π by ring, sin_add_pi]
  · rw [show r + 3 * (π / 2) = (r + π) + π / 2 by ring, sin_add_pi_div_two, cos_add_pi]

/-- The real function `trigEnclose` encloses. -/
noncomputable def Trig.eval : Trig → ℝ → ℝ
  | .sin => Real.sin
  | .cos => Real.cos

/-- The enclosure `trigEnclose` returns for quadrant `q` contains `quadrant q r`. -/
theorem quadrant_spec (prec : ℕ) {R : Ival} {r : ℝ} (hR : R.Contains r) (hr : r ^ 2 ≤ 1) (q : ℤ) :
    (if q = 0 then sinSmall prec R else if q = 1 then cosSmall prec R
      else if q = 2 then (sinSmall prec R).neg else (cosSmall prec R).neg).Contains (quadrant q r) := by
  unfold quadrant
  split_ifs
  · exact sinSmall_spec prec hR (by linarith)
  · exact cosSmall_spec prec hR (by linarith)
  · exact contains_neg (sinSmall_spec prec hR (by linarith))
  · exact contains_neg (cosSmall_spec prec hR (by linarith))

/-- **The enclosures of `sin` and `cos` are sound.** -/
theorem trigEnclose_spec (f : Trig) (z E : ℤ) (prec : ℕ) {I : Ival}
    (h : trigEnclose f z E prec = some I) : I.Contains (f.eval (z * 2 ^ E)) := by
  unfold trigEnclose at h
  generalize hred : reduceHalfPi prec z E = kr at h
  obtain ⟨k, R⟩ := kr
  have hR : R.Contains (z * 2 ^ E - k * (π / 2)) := by
    have := reduceHalfPi_spec prec z E; rw [hred] at this; exact this
  by_cases hbad : R.absLeOne = true
  · have hr1 := absLeOne_spec hR hbad
    simp only [hbad, Bool.not_true, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    cases f
    · have hx : Trig.eval .sin (z * 2 ^ E) = quadrant (k % 4) (z * 2 ^ E - k * (π / 2)) := by
        rw [← sin_add_mul_half_pi]; simp only [Trig.eval]; ring_nf
      rw [hx]; exact quadrant_spec prec hR hr1 _
    · have hx : Trig.eval .cos (z * 2 ^ E) = quadrant ((k + 1) % 4) (z * 2 ^ E - k * (π / 2)) := by
        rw [← sin_add_mul_half_pi]; simp only [Trig.eval]; push_cast
        rw [show (z : ℝ) * 2 ^ E - k * (π / 2) + (k + 1) * (π / 2) = z * 2 ^ E + π / 2 by ring,
          sin_add_pi_div_two]
      rw [hx]; exact quadrant_spec prec hR hr1 _
  · simp [hbad] at h

theorem tanEnclose_spec (z E : ℤ) (prec : ℕ) {I : Ival} (h : tanEnclose z E prec = some I) :
    I.Contains (Real.tan (z * 2 ^ E)) := by
  unfold tanEnclose at h
  split at h
  · next s c hs hc =>
    rw [Real.tan_eq_sin_div_cos]
    exact contains_div (trigEnclose_spec .sin _ _ _ hs) (trigEnclose_spec .cos _ _ _ hc) prec h
  · cases h

end Aeneas.Std.IEEE.CR
