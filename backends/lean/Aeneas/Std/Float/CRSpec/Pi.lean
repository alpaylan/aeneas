module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Real.Pi.Bounds
public import Aeneas.Std.Float.CRSpec.Series
public import Aeneas.Std.Float.CR.Pi
@[expose] public section

/-!
# The enclosures of π are sound

- `atanSmall_spec`: the series enclosure of `arctan t` for `t² ≤ 1/4`.
- `machin`: `π = 16 · arctan (1/5) - 4 · arctan (1/239)` (from `arctan_add` and `arctan_one`).
- `piTable_eq`: the cached table is exactly Machin's enclosure at 2,048 bits; the kernel checks
  it once, here.
- `piIval_spec`: every `piIval prec` contains π.
-/

namespace Aeneas.Std.IEEE.CR

open Ival Real

theorem atanSmall_spec (prec : ℕ) {T : Ival} {t : ℝ} (hT : T.Contains t) {I : Ival}
    (h : atanSmall prec T = some I) : I.Contains (arctan t) := by
  unfold atanSmall at h
  dsimp only at h
  split_ifs at h with hU
  cases h
  have hsq := contains_sq hT
  have ht2 := le_of_leDyadic hsq hU
  have ht2' : t ^ 2 ≤ 1 / 4 := by norm_num at ht2 ⊢; linarith
  have hu1 : t ^ 2 < 1 := by linarith
  have habs : |t| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]; exact hu1
  rw [arctan_eq_series habs]
  exact contains_trim (contains_mul hT
    (atanSeries.enclose_spec prec hsq (atanSeries_valid (by positivity) hu1))) prec

theorem atanInv_spec (prec : ℕ) {n : ℕ} (hn : 0 < n) {I : Ival} (h : atanInv prec n = some I) :
    I.Contains (arctan (1 / n)) := by
  have hp : (point 1).Contains 1 := by simpa using contains_point 1 0
  exact atanSmall_spec prec (contains_divNat hp (prec + 4) hn) h

/-- **Machin's formula.** -/
theorem machin : π = 16 * arctan (1 / 5) - 4 * arctan (1 / 239) := by
  have h1 : arctan (1 / 5) + arctan (1 / 5) = arctan (5 / 12) := by
    rw [arctan_add (by norm_num)]; norm_num
  have h2 : arctan (5 / 12) + arctan (5 / 12) = arctan (120 / 119) := by
    rw [arctan_add (by norm_num)]; norm_num
  have h3 : arctan (120 / 119) + arctan (-(1 / 239)) = arctan 1 := by
    rw [arctan_add (by norm_num)]; norm_num
  rw [arctan_neg, arctan_one] at h3
  linarith

theorem piMachin_spec (prec : ℕ) : (piMachin prec).Contains π := by
  unfold piMachin
  dsimp only
  split
  · next a b ha hb =>
    have hA := atanInv_spec (prec + 8) (by norm_num) ha
    have hB := atanInv_spec (prec + 8) (by norm_num) hb
    rw [machin]
    have := contains_sub (contains_mulInt hA 16) (contains_mulInt hB 4)
    push_cast at this
    exact contains_trim (by convert this using 1; ring) prec
  · simp only [Contains]
    norm_num
    exact ⟨le_of_lt Real.pi_gt_three, Real.pi_le_four⟩

/-- The cached enclosure is Machin's (checked by the kernel). -/
theorem piTable_eq : piMachin piTableBits = piTable := by decide +kernel

theorem piTable_spec : piTable.Contains π := piTable_eq ▸ piMachin_spec piTableBits

theorem piIval_spec (prec : ℕ) : (piIval prec).Contains π := by
  unfold piIval
  split
  · exact contains_trim piTable_spec prec
  · exact piMachin_spec prec

end Aeneas.Std.IEEE.CR
