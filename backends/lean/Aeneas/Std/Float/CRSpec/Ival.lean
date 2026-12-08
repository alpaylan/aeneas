module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Aeneas.Std.Float.CR.Ival
@[expose] public section

/-!
# Interval arithmetic is sound

`Ival.Contains I v`: the real `v` lies in `[I.lo · 2^I.ex, I.hi · 2^I.ex]`. Every operation of
`CR/Ival.lean` contains the result of the corresponding real operation on contained arguments.
-/

namespace Aeneas.Std.IEEE.CR

open Ival

/-- The real `v` lies in the interval `I`. -/
def Ival.Contains (I : Ival) (v : ℝ) : Prop :=
  (I.lo : ℝ) * 2 ^ I.ex ≤ v ∧ v ≤ (I.hi : ℝ) * 2 ^ I.ex

namespace Ival

theorem two_zpow_pos (q : ℤ) : (0 : ℝ) < 2 ^ q := zpow_pos (by norm_num) _

theorem pow2_cast (k : ℕ) : ((pow2 k : ℤ) : ℝ) = 2 ^ k := by
  simp [pow2, Nat.one_shiftLeft]

theorem pow2_pos (k : ℕ) : 0 < pow2 k := by
  simp only [pow2, Nat.one_shiftLeft]; exact_mod_cast Nat.two_pow_pos k

theorem shl_cast (z : ℤ) (k : ℕ) : ((shl z k : ℤ) : ℝ) = z * 2 ^ k := by
  simp [shl, pow2_cast]

/-- Shifting the mantissa up by `k` and the exponent down by `k` keeps the value. -/
theorem shl_zpow (z : ℤ) (k : ℕ) (e : ℤ) : ((shl z k : ℤ) : ℝ) * 2 ^ (e - k) = z * 2 ^ e := by
  rw [shl_cast, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; ring_nf

theorem fdiv_le (z d : ℤ) (hd : 0 < d) : ((fdiv z d : ℤ) : ℝ) * d ≤ z := by
  have := Int.ediv_mul_le z hd.ne'; exact_mod_cast this

theorem le_cdiv (z d : ℤ) (hd : 0 < d) : (z : ℝ) ≤ ((cdiv z d : ℤ) : ℝ) * d := by
  have := Int.ediv_mul_le (-z) hd.ne'
  unfold cdiv; push_cast
  have h : (((-z) / d : ℤ) : ℝ) * d ≤ -z := by exact_mod_cast this
  linarith

theorem fdiv_le_div (z d : ℤ) (hd : 0 < d) : ((fdiv z d : ℤ) : ℝ) ≤ z / d := by
  rw [le_div_iff₀ (by exact_mod_cast hd)]; exact fdiv_le z d hd

theorem div_le_cdiv (z d : ℤ) (hd : 0 < d) : (z : ℝ) / d ≤ ((cdiv z d : ℤ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]; exact le_cdiv z d hd

theorem contains_point (z : ℤ) (e : ℤ) : (point z e).Contains (z * 2 ^ e) := by
  simp [Contains, point]

theorem contains_neg {a : Ival} {x : ℝ} (h : a.Contains x) : a.neg.Contains (-x) := by
  obtain ⟨h1, h2⟩ := h
  simp only [Contains, neg, Int.cast_neg, neg_mul]; constructor <;> linarith

theorem contains_align {a : Ival} {x : ℝ} (h : a.Contains x) {e0 : ℤ} (he : e0 ≤ a.ex) :
    (a.align e0).Contains x := by
  have hk : ((a.ex - e0).toNat : ℤ) = a.ex - e0 := Int.toNat_of_nonneg (by omega)
  have key : ∀ z : ℤ, ((shl z (a.ex - e0).toNat : ℤ) : ℝ) * 2 ^ e0 = z * 2 ^ a.ex := by
    intro z
    have := shl_zpow z (a.ex - e0).toNat a.ex
    rwa [hk, show a.ex - (a.ex - e0) = e0 by ring] at this
  simp only [Contains, align, key]; exact h

theorem contains_add {a b : Ival} {x y : ℝ} (ha : a.Contains x) (hb : b.Contains y) :
    (a.add b).Contains (x + y) := by
  have ha' := contains_align ha (min_le_left a.ex b.ex)
  have hb' := contains_align hb (min_le_right a.ex b.ex)
  obtain ⟨a1, a2⟩ := ha'; obtain ⟨b1, b2⟩ := hb'
  simp only [align] at a1 a2 b1 b2
  simp only [Contains, add, align, Int.cast_add, add_mul]
  constructor <;> linarith

theorem contains_sub {a b : Ival} {x y : ℝ} (ha : a.Contains x) (hb : b.Contains y) :
    (a.sub b).Contains (x - y) := by
  rw [sub_eq_add_neg]; exact contains_add ha (contains_neg hb)

/-- A product of reals in two intervals lies between the least and greatest corner products. -/
theorem mul_between {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  -- `x * y` is between `a * y` and `b * y`, each between its two corners
  have hy : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with h | h
    · exact ⟨min_le_of_left_le (by nlinarith), le_max_of_le_right (by nlinarith)⟩
    · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩
  have hc : ∀ t : ℝ, min (t * c) (t * d) ≤ t * y ∧ t * y ≤ max (t * c) (t * d) := by
    intro t
    rcases le_total 0 t with h | h
    · exact ⟨min_le_of_left_le (by nlinarith), le_max_of_le_right (by nlinarith)⟩
    · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩
  obtain ⟨ha1, ha2⟩ := hc a
  obtain ⟨hb1, hb2⟩ := hc b
  constructor
  · rcases min_choice (a * y) (b * y) with h | h <;> rw [h] at hy
    · exact le_trans (min_le_of_left_le ha1) hy.1
    · exact le_trans (min_le_of_right_le hb1) hy.1
  · rcases max_choice (a * y) (b * y) with h | h <;> rw [h] at hy
    · exact le_trans hy.2 (le_max_of_le_left ha2)
    · exact le_trans hy.2 (le_max_of_le_right hb2)

theorem contains_mul {a b : Ival} {x y : ℝ} (ha : a.Contains x) (hb : b.Contains y) :
    (a.mul b).Contains (x * y) := by
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  have pa := two_zpow_pos a.ex
  have pb := two_zpow_pos b.ex
  -- work with the mantissas: x = X · 2^ea, y = Y · 2^eb
  set X := x / 2 ^ a.ex with hX
  set Y := y / 2 ^ b.ex with hY
  have hx : x = X * 2 ^ a.ex := by rw [hX, div_mul_cancel₀ _ pa.ne']
  have hy : y = Y * 2 ^ b.ex := by rw [hY, div_mul_cancel₀ _ pb.ne']
  rw [hx] at a1 a2; rw [hy] at b1 b2
  have hX1 : (a.lo : ℝ) ≤ X := le_of_mul_le_mul_right a1 pa
  have hX2 : X ≤ a.hi := le_of_mul_le_mul_right a2 pa
  have hY1 : (b.lo : ℝ) ≤ Y := le_of_mul_le_mul_right b1 pb
  have hY2 : Y ≤ b.hi := le_of_mul_le_mul_right b2 pb
  obtain ⟨m1, m2⟩ := mul_between hX1 hX2 hY1 hY2
  have hxy : x * y = X * Y * 2 ^ (a.ex + b.ex) := by
    rw [hx, hy, zpow_add₀ (by norm_num)]; ring
  have pab := two_zpow_pos (a.ex + b.ex)
  simp only [Contains, mul, hxy]
  push_cast
  exact ⟨mul_le_mul_of_nonneg_right m1 pab.le, mul_le_mul_of_nonneg_right m2 pab.le⟩

theorem contains_sq {a : Ival} {x : ℝ} (ha : a.Contains x) : a.sq.Contains (x ^ 2) := by
  obtain ⟨a1, a2⟩ := ha
  have pa := two_zpow_pos a.ex
  set X := x / 2 ^ a.ex with hX
  have hx : x = X * 2 ^ a.ex := by rw [hX, div_mul_cancel₀ _ pa.ne']
  rw [hx] at a1 a2
  have hX1 : (a.lo : ℝ) ≤ X := le_of_mul_le_mul_right a1 pa
  have hX2 : X ≤ a.hi := le_of_mul_le_mul_right a2 pa
  have hsq : x ^ 2 = X * X * 2 ^ (2 * a.ex) := by
    rw [hx, two_mul, zpow_add₀ (by norm_num)]; ring
  have p2 := two_zpow_pos (2 * a.ex)
  unfold sq
  split_ifs with h1 h2
  · have : (0 : ℝ) ≤ a.lo := by exact_mod_cast h1
    simp only [Contains, hsq]; push_cast
    constructor <;> apply mul_le_mul_of_nonneg_right _ p2.le <;> nlinarith
  · have : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    simp only [Contains, hsq]; push_cast
    constructor <;> apply mul_le_mul_of_nonneg_right _ p2.le <;> nlinarith
  · simp only [Contains, hsq]; push_cast
    constructor
    · rw [zero_mul]; exact mul_nonneg (mul_self_nonneg X) p2.le
    · apply mul_le_mul_of_nonneg_right _ p2.le
      rcases le_total 0 X with h | h
      · exact le_max_of_le_right (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)

theorem contains_scale {a : Ival} {x : ℝ} (ha : a.Contains x) (k : ℤ) :
    (a.scale k).Contains (x * 2 ^ k) := by
  obtain ⟨a1, a2⟩ := ha
  have pk := two_zpow_pos k
  simp only [Contains, scale, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right a1 pk.le, mul_le_mul_of_nonneg_right a2 pk.le⟩

theorem contains_mulInt {a : Ival} {x : ℝ} (ha : a.Contains x) (z : ℤ) :
    (a.mulInt z).Contains (x * z) := by
  have := contains_mul ha (contains_point z 0)
  unfold mulInt; simpa using this

/-- Rounding outward keeps every element. -/
theorem contains_trim {a : Ival} {x : ℝ} (ha : a.Contains x) (prec : ℕ) :
    (a.trim prec).Contains x := by
  unfold trim
  dsimp only
  split_ifs with h
  · exact ha
  obtain ⟨a1, a2⟩ := ha
  set k := fastLog2 (max a.lo.natAbs a.hi.natAbs) - prec
  have hp := pow2_pos k
  have pk : ((pow2 k : ℤ) : ℝ) * 2 ^ a.ex = 2 ^ (a.ex + k) := by
    rw [pow2_cast, zpow_add₀ (by norm_num), zpow_natCast, mul_comm]
  have pe := two_zpow_pos a.ex
  constructor
  · calc ((fdiv a.lo (pow2 k) : ℤ) : ℝ) * 2 ^ (a.ex + (k : ℤ))
        = ((fdiv a.lo (pow2 k) : ℤ) : ℝ) * (pow2 k : ℤ) * 2 ^ a.ex := by rw [← pk]; ring
      _ ≤ a.lo * 2 ^ a.ex := mul_le_mul_of_nonneg_right (fdiv_le _ _ hp) pe.le
      _ ≤ x := a1
  · calc x ≤ a.hi * 2 ^ a.ex := a2
      _ ≤ ((cdiv a.hi (pow2 k) : ℤ) : ℝ) * (pow2 k : ℤ) * 2 ^ a.ex :=
          mul_le_mul_of_nonneg_right (le_cdiv _ _ hp) pe.le
      _ = ((cdiv a.hi (pow2 k) : ℤ) : ℝ) * 2 ^ (a.ex + (k : ℤ)) := by rw [← pk]; ring

theorem contains_divNat {a : Ival} {x : ℝ} (ha : a.Contains x) (prec : ℕ) {n : ℕ} (hn : 0 < n) :
    (a.divNat prec n).Contains (x / n) := by
  unfold divNat
  apply contains_trim
  obtain ⟨a1, a2⟩ := ha
  set s := prec + fastLog2 n + 1
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have pe := two_zpow_pos (a.ex - s)
  have hs : (2 : ℝ) ^ s * 2 ^ (a.ex - (s : ℤ)) = 2 ^ a.ex := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; ring_nf
  have key : ∀ z : ℤ, (z : ℝ) * 2 ^ a.ex / n = (z * 2 ^ s / n) * 2 ^ (a.ex - (s : ℤ)) := by
    intro z; rw [← hs]; ring
  constructor
  · have h1 := fdiv_le_div (shl a.lo s) n hn'
    rw [shl_cast] at h1
    calc ((fdiv (shl a.lo s) n : ℤ) : ℝ) * 2 ^ (a.ex - s)
        ≤ (a.lo * 2 ^ s / n) * 2 ^ (a.ex - s) := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) pe.le
      _ = a.lo * 2 ^ a.ex / n := (key a.lo).symm
      _ ≤ x / n := div_le_div_of_nonneg_right a1 hnR.le
  · have h2 := div_le_cdiv (shl a.hi s) n hn'
    rw [shl_cast] at h2
    calc x / n ≤ a.hi * 2 ^ a.ex / n := div_le_div_of_nonneg_right a2 hnR.le
      _ = (a.hi * 2 ^ s / n) * 2 ^ (a.ex - s) := key a.hi
      _ ≤ ((cdiv (shl a.hi s) n : ℤ) : ℝ) * 2 ^ (a.ex - s) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h2) pe.le

theorem contains_invPos {a : Ival} {x : ℝ} (ha : a.Contains x) (prec : ℕ) (hlo : 0 < a.lo) :
    (a.invPos prec).Contains x⁻¹ := by
  unfold invPos
  apply contains_trim
  obtain ⟨a1, a2⟩ := ha
  set s := prec + ilog2 a.hi + 2
  have pe := two_zpow_pos a.ex
  have hloR : (0 : ℝ) < a.lo := by exact_mod_cast hlo
  have hhi : 0 < a.hi := by
    by_contra h; rw [not_lt] at h
    have : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith
  have hhiR : (0 : ℝ) < a.hi := by exact_mod_cast hhi
  have hx : 0 < x := lt_of_lt_of_le (by positivity) a1
  have ps : ((pow2 s : ℤ) : ℝ) * 2 ^ (-a.ex - s) = 2 ^ (-a.ex) := by
    rw [pow2_cast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; ring_nf
  constructor
  · -- ⌊2^s / hi⌋ · 2^(-ex-s) ≤ 1 / (hi · 2^ex) ≤ 1/x
    have h1 := fdiv_le_div (pow2 s) a.hi hhi
    calc ((fdiv (pow2 s) a.hi : ℤ) : ℝ) * 2 ^ (-a.ex - s)
        ≤ ((pow2 s : ℤ) : ℝ) / a.hi * 2 ^ (-a.ex - s) :=
          mul_le_mul_of_nonneg_right h1 (two_zpow_pos _).le
      _ = ((a.hi : ℝ) * 2 ^ a.ex)⁻¹ := by
          rw [div_mul_eq_mul_div, ps, zpow_neg]; field_simp
      _ ≤ x⁻¹ := inv_anti₀ hx a2
  · have h2 := div_le_cdiv (pow2 s) a.lo hlo
    calc x⁻¹ ≤ ((a.lo : ℝ) * 2 ^ a.ex)⁻¹ := inv_anti₀ (by positivity) a1
      _ = ((pow2 s : ℤ) : ℝ) / a.lo * 2 ^ (-a.ex - s) := by
          rw [div_mul_eq_mul_div, ps, zpow_neg]; field_simp
      _ ≤ ((cdiv (pow2 s) a.lo : ℤ) : ℝ) * 2 ^ (-a.ex - s) :=
          mul_le_mul_of_nonneg_right h2 (two_zpow_pos _).le

theorem contains_inv {a : Ival} {x : ℝ} (ha : a.Contains x) (prec : ℕ) {r : Ival}
    (h : a.inv prec = some r) : r.Contains x⁻¹ := by
  unfold inv at h
  split_ifs at h with h1 h2
  · cases h; exact contains_invPos ha prec h1
  · cases h
    have := contains_neg (contains_invPos (contains_neg ha) prec (by simp [neg]; omega))
    rwa [inv_neg, neg_neg] at this

theorem contains_div {a b : Ival} {x y : ℝ} (ha : a.Contains x) (hb : b.Contains y) (prec : ℕ)
    {r : Ival} (h : a.div prec b = some r) : r.Contains (x / y) := by
  unfold div at h
  cases hi : b.inv prec with
  | none => simp [hi] at h
  | some ib =>
    simp only [hi, Option.map_some, Option.some.injEq] at h
    subst h
    exact contains_trim (contains_mul ha (contains_inv hb prec hi)) prec

/-- Widening by `±r · 2^e` contains every point within that distance. -/
theorem contains_widen {a : Ival} {x d : ℝ} (ha : a.Contains x) {r : ℤ} {e : ℤ}
    (hd : |d| ≤ r * 2 ^ e) : (a.widen r e).Contains (x + d) := by
  apply contains_add ha
  simp only [Contains, Int.cast_neg, neg_mul]
  exact ⟨by linarith [neg_abs_le d], le_trans (le_abs_self d) hd⟩

theorem le_of_leDyadic {a : Ival} {x : ℝ} (ha : a.Contains x) {n k : ℤ}
    (h : a.leDyadic n k = true) : x ≤ n * 2 ^ k := by
  unfold leDyadic at h
  have h' : ((shl a.hi (a.ex - min a.ex k).toNat : ℤ) : ℝ) ≤ shl n (k - min a.ex k).toNat := by
    exact_mod_cast of_decide_eq_true h
  have k1 : ((a.ex - min a.ex k).toNat : ℤ) = a.ex - min a.ex k := Int.toNat_of_nonneg (by omega)
  have k2 : ((k - min a.ex k).toNat : ℤ) = k - min a.ex k := Int.toNat_of_nonneg (by omega)
  have e1 := shl_zpow a.hi (a.ex - min a.ex k).toNat a.ex
  have e2 := shl_zpow n (k - min a.ex k).toNat k
  rw [k1, show a.ex - (a.ex - min a.ex k) = min a.ex k by ring] at e1
  rw [k2, show k - (k - min a.ex k) = min a.ex k by ring] at e2
  have p := two_zpow_pos (min a.ex k)
  calc x ≤ a.hi * 2 ^ a.ex := ha.2
    _ = _ := e1.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h' p.le
    _ = n * 2 ^ k := e2

theorem ge_of_geDyadic {a : Ival} {x : ℝ} (ha : a.Contains x) {n k : ℤ}
    (h : a.geDyadic n k = true) : n * 2 ^ k ≤ x := by
  unfold geDyadic at h
  have h' : ((shl n (k - min a.ex k).toNat : ℤ) : ℝ) ≤ shl a.lo (a.ex - min a.ex k).toNat := by
    exact_mod_cast of_decide_eq_true h
  have k1 : ((a.ex - min a.ex k).toNat : ℤ) = a.ex - min a.ex k := Int.toNat_of_nonneg (by omega)
  have k2 : ((k - min a.ex k).toNat : ℤ) = k - min a.ex k := Int.toNat_of_nonneg (by omega)
  have e1 := shl_zpow a.lo (a.ex - min a.ex k).toNat a.ex
  have e2 := shl_zpow n (k - min a.ex k).toNat k
  rw [k1, show a.ex - (a.ex - min a.ex k) = min a.ex k by ring] at e1
  rw [k2, show k - (k - min a.ex k) = min a.ex k by ring] at e2
  have p := two_zpow_pos (min a.ex k)
  calc (n : ℝ) * 2 ^ k = _ := e2.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h' p.le
    _ = a.lo * 2 ^ a.ex := e1
    _ ≤ x := ha.1

end Ival
end Aeneas.Std.IEEE.CR
