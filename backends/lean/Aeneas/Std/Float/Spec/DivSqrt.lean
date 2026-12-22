module
public import Aeneas.Std.Float.Spec.Exact
public import Aeneas.Std.Float.Spec.Isqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-!
# Division and square root are correctly located

`Ext.div p` and `Ext.sqrt p` do not compute exact results; they compute a located value with
enough guard bits for precision `p`. Here: the located value stands for the real quotient or
square root (`Denotes`), and it is `Guarded p`, as `round` requires.
-/

namespace Aeneas.Std.IEEE

/-- The location of `a / d` within a unit is that of its remainder. -/
theorem locOfRem_locates {a d : ℕ} (hd : 0 < d) :
    (Ext.locOfRem (a % d) d).Locates (a / d) ((a : ℝ) / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : (a : ℝ) = d * (a / d : ℕ) + (a % d : ℕ) := by exact_mod_cast (Nat.div_add_mod a d).symm
  have hsplit : (a : ℝ) / d = (a / d : ℕ) + ((a % d : ℕ) : ℝ) / d := by
    rw [hR]; field_simp
  have hr : a % d < d := Nat.mod_lt _ hd
  have hrR : ((a % d : ℕ) : ℝ) < d := by exact_mod_cast hr
  rw [hsplit]
  unfold Ext.locOfRem
  split_ifs with h0 h1 h2
  · simp [Loc.Locates, h0]
  · have h0R : (0 : ℝ) < (a % d : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have h1R : 2 * ((a % d : ℕ) : ℝ) < d := by exact_mod_cast h1
    simp only [Loc.Locates]
    constructor
    · have : (0 : ℝ) < ((a % d : ℕ) : ℝ) / d := by positivity
      linarith
    · have : ((a % d : ℕ) : ℝ) / d < 1 / 2 := by rw [div_lt_iff₀ hdR]; linarith
      linarith
  · have h2R : 2 * ((a % d : ℕ) : ℝ) = d := by exact_mod_cast h2
    simp only [Loc.Locates]
    rw [show ((a % d : ℕ) : ℝ) / d = 1 / 2 by rw [div_eq_iff hdR.ne']; linarith]
  · have h2R : (d : ℝ) < 2 * ((a % d : ℕ) : ℝ) := by
      have : d < 2 * (a % d) := by omega
      exact_mod_cast this
    simp only [Loc.Locates]
    constructor
    · have : 1 / 2 < ((a % d : ℕ) : ℝ) / d := by rw [lt_div_iff₀ hdR]; linarith
      linarith
    · have : ((a % d : ℕ) : ℝ) / d < 1 := by rw [div_lt_iff₀ hdR]; linarith
      linarith

/-- Where `√a` lies relative to `⌊√a⌋`: with `r = a - ⌊√a⌋²`, exactly on it when `r = 0`, below
the middle when `r ≤ ⌊√a⌋`, and above it otherwise (never on it). -/
theorem sqrt_locates (a : ℕ) :
    (if a - Nat.sqrt a * Nat.sqrt a = 0 then Loc.exact
      else if a - Nat.sqrt a * Nat.sqrt a ≤ Nat.sqrt a then .below else .above).Locates
      (Nat.sqrt a) (Real.sqrt a) := by
  set s := Nat.sqrt a
  have h1 : s * s ≤ a := Nat.sqrt_le a
  have h2 : a < (s + 1) * (s + 1) := Nat.lt_succ_sqrt a
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h2R : (a : ℝ) < ((s : ℝ) + 1) ^ 2 := by have : (a : ℝ) < ((s + 1) * (s + 1) : ℕ) := by exact_mod_cast h2
                                               push_cast at this; nlinarith
  have hlt1 : Real.sqrt a < s + 1 := (Real.sqrt_lt' (by positivity)).mpr h2R
  split_ifs with c1 c2
  · have : a = s * s := by omega
    simp only [Loc.Locates]
    rw [this]; push_cast; rw [Real.sqrt_mul_self hs0]
  · have hgt : (s : ℝ) ^ 2 < a := by
      have : s * s < a := by omega
      have : ((s * s : ℕ) : ℝ) < a := by exact_mod_cast this
      push_cast at this; nlinarith
    have hle : (a : ℝ) ≤ s ^ 2 + s := by
      have : a ≤ s * s + s := by omega
      have : (a : ℝ) ≤ ((s * s + s : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; nlinarith
    simp only [Loc.Locates]
    constructor
    · exact (Real.lt_sqrt hs0).mpr hgt
    · rw [Real.sqrt_lt' (by positivity)]; nlinarith
  · have hgt : (s : ℝ) ^ 2 + s + 1 ≤ a := by
      have : s * s + s + 1 ≤ a := by omega
      have : ((s * s + s + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast this
      push_cast at this; nlinarith
    simp only [Loc.Locates]
    constructor
    · rw [Real.lt_sqrt (by positivity)]; nlinarith
    · exact hlt1

theorem sign_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s t : Bool) :
    decide (signR s * a / (signR t * b) < 0) = (s != t) := by
  have := div_pos ha hb
  cases s <;> cases t <;> simp [signR, neg_div, div_neg, this, this.le, not_lt.mpr]

namespace Ext

/-- **Division is correctly located**, with `p + 2` guard bits. -/
theorem div_denotes (p : ℕ) {x y : Located} (hx : (Ext.num x).IsExact) (hy : (Ext.num y).IsExact) :
    ∃ l, div p (.num x) (.num y) = .num l ∧
      l.Denotes ((Ext.num x).toReal / (Ext.num y).toReal) ∧ l.Guarded p := by
  simp only [IsExact] at hx hy
  refine ⟨_, rfl, ?_, ?_⟩
  all_goals
    set L := log2 y.mant
    set k := p + 2 + L
    have hyL : y.mant < 2 ^ (L + 1) := by
      simp only [L, log2_eq]; exact (Nat.log2_lt hy.2.ne').mp (Nat.lt_succ_self _)
    have hbig : 2 ^ (p + 1) * y.mant ≤ x.mant <<< k := by
      rw [Nat.shiftLeft_eq]
      calc 2 ^ (p + 1) * y.mant ≤ 2 ^ (p + 1) * 2 ^ (L + 1) := Nat.mul_le_mul_left _ hyL.le
        _ = 2 ^ k := by rw [← pow_add]; congr 1; omega
        _ ≤ x.mant * 2 ^ k := Nat.le_mul_of_pos_left _ hx.2
    have hq : 2 ^ (p + 1) ≤ (x.mant <<< k) / y.mant :=
      (Nat.le_div_iff_mul_le hy.2).mpr hbig
  · -- the quotient denotes x / y
    have hxR := abs_toReal_num (x := x)
    have hyR := abs_toReal_num (x := y)
    have hpx : (0 : ℝ) < x.mant * 2 ^ x.ex := by
      have := zpow_pos (by norm_num : (0 : ℝ) < 2) x.ex; have : (0 : ℝ) < x.mant := by exact_mod_cast hx.2
      positivity
    have hpy : (0 : ℝ) < y.mant * 2 ^ y.ex := by
      have := zpow_pos (by norm_num : (0 : ℝ) < 2) y.ex; have : (0 : ℝ) < y.mant := by exact_mod_cast hy.2
      positivity
    have hxne : (Ext.num x).toReal ≠ 0 := by intro h; rw [h, abs_zero] at hxR; linarith
    have hyne : (Ext.num y).toReal ≠ 0 := by intro h; rw [h, abs_zero] at hyR; linarith
    refine ⟨div_ne_zero hxne hyne, ?_, lt_of_lt_of_le (Nat.two_pow_pos _) hq, ?_⟩
    · -- sign
      simp only [toReal_num, mul_assoc]
      rw [sign_div hpx hpy]
    · rw [abs_div, hxR, hyR]
      have hloc := locOfRem_locates (a := x.mant <<< k) hy.2
      convert hloc using 1
      have hk : ((x.mant <<< k : ℕ) : ℝ) = x.mant * 2 ^ (k : ℤ) := by
        rw [Nat.shiftLeft_eq]; push_cast; rw [zpow_natCast]
      rw [hk]
      have hz : (2 : ℝ) ^ (x.ex - y.ex - (k : ℤ)) = 2 ^ x.ex / 2 ^ y.ex / 2 ^ (k : ℤ) := by
        rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num)]
      rw [hz]
      have := zpow_pos (by norm_num : (0 : ℝ) < 2) y.ex
      have := zpow_pos (by norm_num : (0 : ℝ) < 2) (k : ℤ)
      have := zpow_pos (by norm_num : (0 : ℝ) < 2) x.ex
      field_simp
  · exact Or.inr hq

/-- **Square root is correctly located**, with `p + 2` guard bits. -/
theorem sqrt_denotes (p : ℕ) {x : Located} (hx : (Ext.num x).IsExact) (hs : x.sign = false) :
    ∃ l, sqrt p (.num x) = .num l ∧
      l.Denotes (Real.sqrt (Ext.num x).toReal) ∧ l.Guarded p := by
  simp only [IsExact] at hx
  simp only [sqrt, hs, Bool.false_eq_true, reduceIte]
  refine ⟨_, rfl, ?_⟩
  set k0 := 2 * (p + 2)
  set k : ℕ := if (x.ex - k0) % 2 = 0 then k0 else k0 + 1
  set a := x.mant <<< k
  have hk0 : k0 ≤ k := by simp only [k]; split <;> omega
  have heven : (x.ex - k) % 2 = 0 := by simp only [k]; split <;> push_cast <;> omega
  set h := (x.ex - k) / 2
  have hh : x.ex = k + 2 * h := by omega
  have ha : (2 : ℕ) ^ k ≤ a := by
    simp only [a, Nat.shiftLeft_eq]; exact Nat.le_mul_of_pos_left _ hx.2
  have hsq : 2 ^ (p + 2) ≤ Nat.sqrt a := by
    rw [Nat.le_sqrt]
    calc 2 ^ (p + 2) * 2 ^ (p + 2) = 2 ^ k0 := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk0
      _ ≤ a := ha
  rw [isqrt_eq]
  refine ⟨?_, ?_⟩
  · -- the value
    have hv : (Ext.num x).toReal = (a : ℝ) * (2 ^ h) ^ 2 := by
      rw [toReal_num, hs]
      simp only [signR, Bool.false_eq_true, reduceIte, one_mul, a, Nat.shiftLeft_eq]
      push_cast
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_assoc, ← zpow_add₀ (by norm_num), hh]
      congr 2; push_cast; ring
    have hpos : (0 : ℝ) < 2 ^ h := zpow_pos (by norm_num) _
    have hapos : (0 : ℝ) < a := by
      have : 0 < a := lt_of_lt_of_le (Nat.two_pow_pos k) ha
      exact_mod_cast this
    have hroot : Real.sqrt (Ext.num x).toReal = Real.sqrt a * 2 ^ h := by
      rw [hv, Real.sqrt_mul hapos.le, Real.sqrt_sq hpos.le]
    have hrpos : 0 < Real.sqrt a := Real.sqrt_pos.mpr hapos
    refine ⟨by rw [hroot]; positivity, by simp [hroot]; positivity,
      lt_of_lt_of_le (Nat.two_pow_pos _) hsq, ?_⟩
    rw [abs_of_pos (by rw [hroot]; positivity), hroot, mul_div_assoc, div_self hpos.ne', mul_one]
    exact sqrt_locates a
  · right
    calc 2 ^ (p + 1) ≤ 2 ^ (p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := hsq

end Ext

end Aeneas.Std.IEEE
