module
public import Aeneas.Std.Float.CRSpec.Ival
public import Aeneas.Std.Float.CRSpec.Ziv
public import Aeneas.Std.Float.CR.Hypot
public import Aeneas.Std.Float.Spec.Isqrt
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section

/-!
# The square-root and `hypot` enclosures are sound

`contains_sqrtNonneg`: if `a` contains `v`, then `a.sqrtNonneg prec` contains `√v`. With
`L = a.lo · 2^s` and `2^s · 2^(2q) = 2^a.ex`, the lower endpoint is `⌊√L⌋ · 2^q ≤ √L · 2^q =
√(a.lo · 2^a.ex) ≤ √v`, and the upper one is symmetric with `⌈√H⌉`.
-/

namespace Aeneas.Std.IEEE.CR

open Ival

theorem nat_isqrt_le_sqrt (n : ℕ) : ((isqrt n : ℕ) : ℝ) ≤ Real.sqrt n := by
  rw [isqrt_eq]; exact Real.nat_sqrt_le_real_sqrt

theorem sqrt_le_isqrtCeil (n : ℕ) : Real.sqrt n ≤ ((isqrtCeil n : ℕ) : ℝ) := by
  unfold isqrtCeil
  dsimp only
  split
  · next h =>
    have h' : ((isqrt n : ℕ) : ℝ) * isqrt n = n := by exact_mod_cast h
    rw [← h', Real.sqrt_mul_self (Nat.cast_nonneg _)]
  · rw [isqrt_eq]; push_cast; exact Real.real_sqrt_le_nat_sqrt_succ

namespace Ival

/-- `√(N · 2^s · 2^(2q)) = √(N · 2^s) · 2^q`, the scaling step of `sqrtNonneg`. -/
theorem sqrt_scaled (N : ℝ) (hN : 0 ≤ N) (q : ℤ) :
    Real.sqrt (N * (2 ^ q) ^ 2) = Real.sqrt N * 2 ^ q := by
  rw [Real.sqrt_mul hN, Real.sqrt_sq (two_zpow_pos q).le]

theorem contains_sqrtNonneg {a : Ival} {v : ℝ} (ha : a.Contains v) (prec : ℕ) {r : Ival}
    (h : a.sqrtNonneg prec = some r) : r.Contains (Real.sqrt v) := by
  unfold sqrtNonneg at h
  split at h
  · cases h
  next hlo =>
  simp only [Option.some.injEq] at h
  subst h
  rw [not_lt] at hlo
  obtain ⟨a1, a2⟩ := ha
  set q : ℤ := a.ex / 2 - prec with hq
  set s : ℕ := (a.ex - 2 * q).toNat with hs
  have hs' : (s : ℤ) = a.ex - 2 * q := by
    rw [hs, Int.toNat_of_nonneg]; omega
  -- `2^a.ex = 2^s · (2^q)^2`
  have hpow : (2 : ℝ) ^ a.ex = (2 : ℝ) ^ s * ((2 : ℝ) ^ q) ^ 2 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; omega
  have hhi : 0 ≤ a.hi := by
    by_contra hc; rw [not_le] at hc
    have : (a.hi : ℝ) * 2 ^ a.ex < 0 :=
      mul_neg_of_neg_of_pos (by exact_mod_cast hc) (two_zpow_pos _)
    have : (0 : ℝ) ≤ a.lo * 2 ^ a.ex := mul_nonneg (by exact_mod_cast hlo) (two_zpow_pos _).le
    linarith
  have castL : (((a.lo.toNat <<< s : ℕ)) : ℝ) = a.lo * 2 ^ s := by
    have : ((a.lo.toNat : ℕ) : ℝ) = (a.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hlo
    rw [Nat.shiftLeft_eq]; push_cast; rw [this]
  have castH : (((a.hi.toNat <<< s : ℕ)) : ℝ) = a.hi * 2 ^ s := by
    have : ((a.hi.toNat : ℕ) : ℝ) = (a.hi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hhi
    rw [Nat.shiftLeft_eq]; push_cast; rw [this]
  have eL : (a.lo : ℝ) * 2 ^ a.ex = ((a.lo.toNat <<< s : ℕ) : ℝ) * ((2 : ℝ) ^ q) ^ 2 := by
    rw [castL, hpow]; ring
  have eH : (a.hi : ℝ) * 2 ^ a.ex = ((a.hi.toNat <<< s : ℕ) : ℝ) * ((2 : ℝ) ^ q) ^ 2 := by
    rw [castH, hpow]; ring
  have pq := two_zpow_pos q
  constructor
  · -- `⌊√L⌋ · 2^q ≤ √L · 2^q = √(lo · 2^ex) ≤ √v`
    have h1 : Real.sqrt ((a.lo : ℝ) * 2 ^ a.ex) ≤ Real.sqrt v := Real.sqrt_le_sqrt a1
    rw [eL, sqrt_scaled _ (Nat.cast_nonneg _)] at h1
    have h2 := nat_isqrt_le_sqrt (a.lo.toNat <<< s)
    have : ((isqrt (a.lo.toNat <<< s) : ℕ) : ℝ) * 2 ^ q ≤
        Real.sqrt ((a.lo.toNat <<< s : ℕ) : ℝ) * 2 ^ q :=
      mul_le_mul_of_nonneg_right h2 pq.le
    push_cast at this ⊢
    linarith
  · have h1 : Real.sqrt v ≤ Real.sqrt ((a.hi : ℝ) * 2 ^ a.ex) := Real.sqrt_le_sqrt a2
    rw [eH, sqrt_scaled _ (Nat.cast_nonneg _)] at h1
    have h2 := sqrt_le_isqrtCeil (a.hi.toNat <<< s)
    have : Real.sqrt ((a.hi.toNat <<< s : ℕ) : ℝ) * 2 ^ q ≤
        ((isqrtCeil (a.hi.toNat <<< s) : ℕ) : ℝ) * 2 ^ q :=
      mul_le_mul_of_nonneg_right h2 pq.le
    push_cast at this ⊢
    linarith

end Ival

/-- **The `hypot` enclosure is sound.** -/
theorem hypotEnclose_spec (xz xe yz ye : ℤ) :
    Encloses (hypotEnclose xz xe yz ye)
      (Real.sqrt (((xz : ℝ) * 2 ^ xe) ^ 2 + ((yz : ℝ) * 2 ^ ye) ^ 2)) := by
  intro prec I h
  exact contains_sqrtNonneg
    (contains_add (contains_sq (contains_point xz xe)) (contains_sq (contains_point yz ye)))
    _ h

end Aeneas.Std.IEEE.CR
