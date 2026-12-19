module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Aeneas.Std.Float.CRSpec.Ival
public import Aeneas.Std.Float.CR.Series
@[expose] public section

/-!
# Alternating series enclosures are sound

`AltSeries.enclose_spec`: when the terms `uⁿ / den n` are summable and decrease, the enclosure
contains the alternating sum `∑ (-1)ⁿ uⁿ / den n` (Leibniz's bound, Mathlib's
`alternating_series_error_bound`).

The three series of `CR/Series.lean` are what they claim to be:
- `sin_eq_series`: `sin t = t · ∑ (-1)ⁿ (t²)ⁿ / (2n+1)!`, terms decreasing for `t² ≤ 6`;
- `cos_eq_series`: `cos t = ∑ (-1)ⁿ (t²)ⁿ / (2n)!`, terms decreasing for `t² ≤ 2`;
- `arctan_eq_series`: `arctan t = t · ∑ (-1)ⁿ (t²)ⁿ / (2n+1)` for `|t| < 1`.
-/

namespace Aeneas.Std.IEEE.CR

open Ival Finset

namespace AltSeries

/-- The terms `uⁿ / den n` of a series at `u`. -/
noncomputable def term (s : AltSeries) (u : ℝ) (n : ℕ) : ℝ := u ^ n / s.den n

/-- The alternating sum of a series at `u`. -/
noncomputable def sum (s : AltSeries) (u : ℝ) : ℝ := ∑' n, (-1) ^ n * s.term u n

/-- The conditions under which `enclose` is sound at `u`. -/
structure Valid (s : AltSeries) (u : ℝ) : Prop where
  den_pos : ∀ n, 0 < s.den n
  antitone : Antitone (s.term u)
  summable : Summable (s.term u)

theorem go_spec (s : AltSeries) (prec : ℕ) {U : Ival} {u : ℝ} (hU : U.Contains u) (hv : s.Valid u) :
    ∀ fuel n {pw acc : Ival}, pw.Contains (u ^ n) →
      acc.Contains (∑ i ∈ range n, (-1) ^ i * s.term u i) →
      (s.go prec U fuel n (s.den n) pw acc).Contains (s.sum u)
  | fuel, n, pw, acc, hpw, hacc => by
    have ht : (pw.divNat prec (s.den n)).Contains (s.term u n) := contains_divNat hpw prec (hv.den_pos n)
    -- the stopping rule: the sum is within the next term of the partial sum
    have hstop : ((acc.widen (pw.divNat prec (s.den n)).hi (pw.divNat prec (s.den n)).ex)).Contains
        (s.sum u) := by
      have hb := alternating_series_error_bound (s.term u) hv.antitone hv.summable n
      have := contains_widen hacc (d := s.sum u - ∑ i ∈ range n, (-1) ^ i * s.term u i)
        (le_trans hb ht.2)
      simpa using this
    unfold go
    cases fuel with
    | zero => exact hstop
    | succ fuel =>
      dsimp only
      have hpw' : (Ival.trim prec (pw.mul U)).Contains (u ^ (n + 1)) := by
        rw [pow_succ]; exact contains_trim (contains_mul hpw hU) prec
      split_ifs with hsmall hn
      · exact hstop
      · have : (-1 : ℝ) ^ n = 1 := Even.neg_one_pow (Nat.even_iff.mpr hn)
        refine go_spec s prec hU hv fuel (n + 1) hpw' (contains_trim ?_ _)
        rw [sum_range_succ, this, one_mul]; exact contains_add hacc ht
      · have : (-1 : ℝ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        refine go_spec s prec hU hv fuel (n + 1) hpw' (contains_trim ?_ _)
        rw [sum_range_succ, this, neg_one_mul, ← sub_eq_add_neg]; exact contains_sub hacc ht

/-- **The enclosure contains the alternating sum.** -/
theorem enclose_spec (s : AltSeries) (prec : ℕ) {U : Ival} {u : ℝ} (hU : U.Contains u)
    (hv : s.Valid u) : (s.enclose prec U).Contains (s.sum u) :=
  go_spec s prec hU hv prec 0 (by simpa using contains_point 1 0) (by simpa using contains_point 0 0)

/-- Terms that shrink by at least the factor `den n / den (n+1)` times `u` are antitone. -/
theorem antitone_of_step {s : AltSeries} {u : ℝ} (hu : 0 ≤ u) (hpos : ∀ n, 0 < s.den n)
    (hstep : ∀ n, u * s.den n ≤ s.den (n + 1)) : Antitone (s.term u) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold term
  have h0 : (0 : ℝ) < s.den n := by exact_mod_cast hpos n
  have h1 : (0 : ℝ) < s.den (n + 1) := by exact_mod_cast hpos (n + 1)
  rw [div_le_div_iff₀ h1 h0, pow_succ]
  have := hstep n
  have hun : 0 ≤ u ^ n := pow_nonneg hu n
  calc u ^ n * u * s.den n = u ^ n * (u * s.den n) := by ring
    _ ≤ u ^ n * s.den (n + 1) := mul_le_mul_of_nonneg_left this hun

end AltSeries

/-! ## The three series -/

theorem sinSeries_den (n : ℕ) : sinSeries.den n = (2 * n + 1).factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sinSeries.den n * ((2 * n + 2) * (2 * n + 3)) = _
    rw [ih, show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by ring, Nat.factorial_succ (2 * n + 2),
      show 2 * n + 2 = (2 * n + 1) + 1 by ring, Nat.factorial_succ (2 * n + 1)]
    ring

theorem cosSeries_den (n : ℕ) : cosSeries.den n = (2 * n).factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cosSeries.den n * ((2 * n + 1) * (2 * n + 2)) = _
    rw [ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    ring

theorem atanSeries_den (n : ℕ) : atanSeries.den n = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [AltSeries.den, atanSeries]; ring

theorem summable_factorial_terms {u : ℝ} (hu : 0 ≤ u) {d : ℕ → ℕ} (hd : ∀ n, n.factorial ≤ d n) :
    Summable (fun n => u ^ n / (d n : ℝ)) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (Real.summable_pow_div_factorial u)
  intro n
  apply div_le_div_of_nonneg_left (pow_nonneg hu n) (by exact_mod_cast Nat.factorial_pos n)
  exact_mod_cast hd n

theorem sinSeries_valid {u : ℝ} (hu : 0 ≤ u) (h6 : u ≤ 6) : sinSeries.Valid u where
  den_pos n := by rw [sinSeries_den]; exact Nat.factorial_pos _
  antitone := AltSeries.antitone_of_step hu (fun n => by rw [sinSeries_den]; exact Nat.factorial_pos _)
    (fun n => by
      show u * (sinSeries.den n : ℝ) ≤ ((sinSeries.den n * ((2 * n + 2) * (2 * n + 3)) : ℕ) : ℝ)
      push_cast
      have hd : (0 : ℝ) ≤ sinSeries.den n := Nat.cast_nonneg _
      have hk : (6 : ℝ) ≤ (2 * n + 2) * (2 * n + 3) := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith [mul_le_mul_of_nonneg_right (le_trans h6 hk) hd])
  summable := by
    unfold AltSeries.term
    simp only [sinSeries_den]
    exact summable_factorial_terms hu (fun n => Nat.factorial_le (by omega))

theorem cosSeries_valid {u : ℝ} (hu : 0 ≤ u) (h2 : u ≤ 2) : cosSeries.Valid u where
  den_pos n := by rw [cosSeries_den]; exact Nat.factorial_pos _
  antitone := AltSeries.antitone_of_step hu (fun n => by rw [cosSeries_den]; exact Nat.factorial_pos _)
    (fun n => by
      show u * (cosSeries.den n : ℝ) ≤ ((cosSeries.den n * ((2 * n + 1) * (2 * n + 2)) : ℕ) : ℝ)
      push_cast
      have hd : (0 : ℝ) ≤ cosSeries.den n := Nat.cast_nonneg _
      have hk : (2 : ℝ) ≤ (2 * n + 1) * (2 * n + 2) := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith [mul_le_mul_of_nonneg_right (le_trans h2 hk) hd])
  summable := by
    unfold AltSeries.term
    simp only [cosSeries_den]
    exact summable_factorial_terms hu (fun n => Nat.factorial_le (by omega))

theorem atanSeries_valid {u : ℝ} (hu : 0 ≤ u) (h1 : u < 1) : atanSeries.Valid u where
  den_pos n := by rw [atanSeries_den]; omega
  antitone := AltSeries.antitone_of_step hu (fun n => by rw [atanSeries_den]; omega)
    (fun n => by
      simp only [atanSeries_den]; push_cast
      nlinarith)
  summable := by
    unfold AltSeries.term
    simp only [atanSeries_den]
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ (summable_geometric_of_lt_one hu h1)
    intro n
    apply div_le_self (pow_nonneg hu n)
    push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- `sin t = t · ∑ (-1)ⁿ (t²)ⁿ / (2n+1)!`. -/
theorem sin_eq_series (t : ℝ) : Real.sin t = t * sinSeries.sum (t ^ 2) := by
  unfold AltSeries.sum
  have hs : Summable (sinSeries.term (t ^ 2)) := by
    unfold AltSeries.term; simp only [sinSeries_den]
    exact summable_factorial_terms (by positivity) (fun n => Nat.factorial_le (by omega))
  have h := (hs.alternating.hasSum.mul_left t)
  refine (Real.hasSum_sin t).unique ?_
  convert h using 1
  funext n
  simp only [AltSeries.term, sinSeries_den]
  rw [pow_succ, pow_mul]; ring

/-- `cos t = ∑ (-1)ⁿ (t²)ⁿ / (2n)!`. -/
theorem cos_eq_series (t : ℝ) : Real.cos t = cosSeries.sum (t ^ 2) := by
  unfold AltSeries.sum
  have hs : Summable (cosSeries.term (t ^ 2)) := by
    unfold AltSeries.term; simp only [cosSeries_den]
    exact summable_factorial_terms (by positivity) (fun n => Nat.factorial_le (by omega))
  refine (Real.hasSum_cos t).unique ?_
  convert hs.alternating.hasSum using 1
  funext n
  simp only [AltSeries.term, cosSeries_den]
  rw [pow_mul]; ring

/-- `arctan t = t · ∑ (-1)ⁿ (t²)ⁿ / (2n+1)` for `|t| < 1`. -/
theorem arctan_eq_series {t : ℝ} (ht : |t| < 1) : Real.arctan t = t * atanSeries.sum (t ^ 2) := by
  unfold AltSeries.sum
  have hu : t ^ 2 < 1 := by nlinarith [abs_nonneg t, sq_abs t]
  have hs := (atanSeries_valid (by positivity) hu).summable
  have h := (hs.alternating.hasSum.mul_left t)
  refine (Real.hasSum_arctan (by simpa using ht)).unique ?_
  convert h using 1
  funext n
  simp only [AltSeries.term, atanSeries_den]
  push_cast
  rw [pow_succ, pow_mul]; ring

end Aeneas.Std.IEEE.CR
