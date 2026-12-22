module
public import Aeneas.Std.Float.IEEE.Isqrt
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# The integer square root is `Nat.sqrt`

This proves the fuel bound of `isqrt`, which M1 only tested. With `s = ⌊√n⌋`, one Newton step
from `x ≥ s` stays `≥ s` (`step_ge`), decreases strictly while `x > s` (`step_lt`), and halves the
excess over `s + 1` (`step_halves`). From `x₀ = 2^(⌊log₂ n⌋/2 + 1)` the excess is below
`2^(log₂ n + 2)`, so `log₂ n + 4` steps reach `s` and stop there.
-/

namespace Aeneas.Std.IEEE

/-- A Newton step never goes below `⌊√n⌋`. -/
theorem step_ge {n x : ℕ} (hx : 0 < x) : Nat.sqrt n ≤ (x + n / x) / 2 := by
  set s := Nat.sqrt n
  have hs : s * s ≤ n := Nat.sqrt_le n
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  by_contra hc
  rw [not_le] at hc
  -- otherwise n < x (⌊n/x⌋ + 1) ≤ s², by the AM-GM inequality
  set q := n / x
  have hq : n < x * (q + 1) := Nat.lt_mul_div_succ n hx
  have h1 : ((x : ℤ) + q + 1) ≤ 2 * s := by omega
  have key : (x : ℤ) * (q + 1) ≤ s * s := by
    nlinarith [sq_nonneg ((x : ℤ) - (q + 1)), h1, mul_self_nonneg ((x : ℤ) + q + 1)]
  have : x * (q + 1) ≤ s * s := by exact_mod_cast key
  omega

/-- Above `⌊√n⌋`, a Newton step decreases. -/
theorem step_lt {n x : ℕ} (h : Nat.sqrt n < x) : (x + n / x) / 2 < x := by
  have hx : 0 < x := by omega
  have : n < x * x := Nat.sqrt_lt.mp h
  have : n / x < x := (Nat.div_lt_iff_lt_mul hx).mpr this
  omega

/-- Above `⌊√n⌋ + 1`, a Newton step at least halves the excess: `2 y ≤ x + ⌊√n⌋`. -/
theorem step_halves {n x : ℕ} (h : Nat.sqrt n + 1 ≤ x) : 2 * ((x + n / x) / 2) ≤ x + Nat.sqrt n := by
  set s := Nat.sqrt n
  have hlt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hx : 0 < x := by omega
  have : n / x ≤ s := by
    have : n / x ≤ n / (s + 1) := Nat.div_le_div_left h (by omega)
    have : n / (s + 1) < s + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
    omega
  omega

/-- From `x ≥ ⌊√n⌋` with excess over `⌊√n⌋ + 1` below `2^j`, `j + 2` steps give `⌊√n⌋`. -/
theorem isqrtIter_eq (n : ℕ) : ∀ j x, Nat.sqrt n ≤ x → x < Nat.sqrt n + 1 + 2 ^ j →
    isqrtIter (j + 2) n x = Nat.sqrt n := by
  set s := Nat.sqrt n
  -- at `x = s` the iteration stops
  have stop : ∀ f, isqrtIter (f + 1) n s = s := by
    intro f
    by_cases hs : s = 0
    · rw [hs]; simp [isqrtIter]
    · have := step_ge (n := n) (x := s) (by omega); simp [isqrtIter]; omega
  -- one step from `x > s` lands in `[s, x)`
  have step : ∀ f x, s < x → isqrtIter (f + 1) n x = isqrtIter f n ((x + n / x) / 2) := by
    intro f x hx; have := step_lt (n := n) hx; simp [isqrtIter, this]
  intro j
  induction j with
  | zero =>
    intro x h1 h2
    rcases (show x = s ∨ x = s + 1 by omega) with rfl | rfl
    · exact stop 1
    · rw [step 1 _ (by omega)]
      have hge := step_ge (n := n) (x := s + 1) (by omega)
      have hlt := step_lt (n := n) (x := s + 1) (by omega)
      rw [show (s + 1 + n / (s + 1)) / 2 = s by omega]; exact stop 0
  | succ j ih =>
    intro x h1 h2
    by_cases hx : x = s
    · rw [hx]; exact stop _
    · rw [show j + 1 + 2 = (j + 2) + 1 by omega, step _ _ (by omega)]
      apply ih
      · exact step_ge (by omega)
      · have hh := step_halves (n := n) (x := x) (by omega)
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega

/-- **`isqrt` is the integer square root.** -/
theorem isqrt_eq (n : ℕ) : isqrt n = Nat.sqrt n := by
  unfold isqrt
  split
  · next h => subst h; rfl
  · next h =>
    rw [log2_eq]
    set L := Nat.log2 n
    have hn : n < 2 ^ (L + 1) := (Nat.log2_lt h).mp (Nat.lt_succ_self _)
    set x0 := 2 ^ (L / 2 + 1)
    have hx0 : n < x0 * x0 := by
      have : 2 ^ (L + 1) ≤ x0 * x0 := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h1 : Nat.sqrt n ≤ x0 := (Nat.sqrt_lt.mpr hx0).le
    have h2 : x0 < Nat.sqrt n + 1 + 2 ^ (L + 2) := by
      have : x0 ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact isqrtIter_eq n (L + 2) x0 h1 h2

theorem isqrt_spec (n : ℕ) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  rw [isqrt_eq]; exact ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩

end Aeneas.Std.IEEE
