module
public import Aeneas.Std.Float.Spec.Round
public import Aeneas.Std.Float.IEEE.Exact
public import Aeneas.Std.Float.IEEE.Decode
public import Mathlib.Algebra.Order.Floor.Semifield
@[expose] public section

/-!
# The exact operations compute exact values

An `Ext` is *exact* when it is a zero or an exact located number. Decoded bit patterns are exact,
and `add`, `mul`, `fma` and `fmod` of exact values are exact and stand for the real sum, product,
fused product-sum and remainder.
-/

namespace Aeneas.Std.IEEE

namespace Ext

/-- A finite exact value: a zero, or an exact located number with a positive mantissa. -/
def IsExact : Ext → Prop
  | .zero _ => True
  | .num x  => x.loc = .exact ∧ 0 < x.mant
  | _ => False

/-- The real value of an exact `Ext`. -/
noncomputable def toReal : Ext → ℝ
  | .num x => x.toReal
  | _ => 0

theorem IsExact.denotes {r : Ext} (h : r.IsExact) : r.Denotes r.toReal := by
  cases r <;> simp only [IsExact] at h <;> simp only [Denotes, toReal]
  exact Located.denotes_toReal h.1 h.2

/-- The value of `signed s n`. -/
theorem signed_cast (s : Bool) (n : ℕ) : ((signed s n : ℤ) : ℝ) = signR s * n := by
  cases s <;> simp [signed, signR]

/-- `ofDyadic z t ex` is exact and stands for `t · 2^ex`. -/
theorem ofDyadic_exact (z : Bool) (t ex : ℤ) :
    (ofDyadic z t ex).IsExact ∧ (ofDyadic z t ex).toReal = t * 2 ^ ex := by
  unfold ofDyadic
  split
  · next h => simp [IsExact, toReal, h]
  · next h =>
    refine ⟨⟨rfl, Int.natAbs_pos.mpr h⟩, ?_⟩
    simp only [toReal, Located.toReal, signR]
    by_cases hn : t < 0
    · simp [hn, Nat.cast_natAbs, abs_of_neg hn]
    · simp [hn, Nat.cast_natAbs, abs_of_nonneg (not_lt.mp hn)]

/-- `ofInt z` is exact and stands for `z`. -/
theorem ofInt_exact (z : ℤ) : (ofInt z).IsExact ∧ (ofInt z).toReal = z := by
  have := ofDyadic_exact false z 0
  unfold ofInt; unfold ofDyadic at this
  split <;> simp_all

theorem toReal_num {x : Located} : (Ext.num x).toReal = signR x.sign * x.mant * 2 ^ x.ex := rfl

/-- A mantissa shifted to a smaller exponent `e0` keeps its value. -/
theorem shift_nat_toReal (mt : ℕ) (ex e0 : ℤ) (h : e0 ≤ ex) :
    ((mt <<< (ex - e0).toNat : ℕ) : ℝ) * 2 ^ e0 = mt * 2 ^ ex := by
  have h2 : (2 : ℝ) ^ ex = 2 ^ (((ex - e0).toNat : ℕ) : ℤ) * 2 ^ e0 := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; omega
  rw [Nat.shiftLeft_eq, h2, zpow_natCast]; push_cast; ring

/-- An exact number shifted to a smaller exponent `e0`. -/
theorem shift_toReal (s : Bool) (mt : ℕ) (ex e0 : ℤ) (h : e0 ≤ ex) :
    (((signed s (mt <<< (ex - e0).toNat)) : ℤ) : ℝ) * 2 ^ e0 = signR s * mt * 2 ^ ex := by
  rw [signed_cast, mul_assoc, shift_nat_toReal mt ex e0 h, mul_assoc]

/-- **Addition is exact.** -/
theorem add_exact (mode : Mode) {x y : Ext} (hx : x.IsExact) (hy : y.IsExact) :
    (add mode x y).IsExact ∧ (add mode x y).toReal = x.toReal + y.toReal := by
  cases x <;> cases y <;> simp only [IsExact] at hx hy <;> simp only [add]
  all_goals try first
    | (simp [IsExact, toReal]; done)
    | (exact ⟨hy, by simp [toReal]⟩)
    | (exact ⟨hx, by simp [toReal]⟩)
  -- num + num
  rename_i x y
  refine ⟨(ofDyadic_exact _ _ _).1, ?_⟩
  rw [(ofDyadic_exact _ _ _).2]; push_cast
  rw [add_mul, shift_toReal _ _ _ _ (min_le_left _ _), shift_toReal _ _ _ _ (min_le_right _ _)]
  rfl

/-- **Multiplication is exact.** -/
theorem mul_exact {x y : Ext} (hx : x.IsExact) (hy : y.IsExact) :
    (mul x y).IsExact ∧ (mul x y).toReal = x.toReal * y.toReal := by
  cases x <;> cases y <;> simp only [IsExact] at hx hy <;> simp only [mul]
  all_goals try (simp [IsExact, toReal]; done)
  rename_i x y
  refine ⟨⟨rfl, Nat.mul_pos hx.2 hy.2⟩, ?_⟩
  simp only [toReal, Located.toReal, signR]
  rw [zpow_add₀ (by norm_num)]
  cases x.sign <;> cases y.sign <;> push_cast <;> simp <;> ring

/-- **Fused multiply-add is exact**: one exact product, one exact sum. -/
theorem fma_exact (mode : Mode) {x y z : Ext} (hx : x.IsExact) (hy : y.IsExact) (hz : z.IsExact) :
    (fma mode x y z).IsExact ∧ (fma mode x y z).toReal = x.toReal * y.toReal + z.toReal := by
  have hm := mul_exact hx hy
  have ha := add_exact mode hm.1 hz
  rw [hm.2] at ha; exact ha

/-- The magnitude of an exact located number, as a real. -/
theorem abs_toReal_num {x : Located} : |(Ext.num x).toReal| = x.mant * 2 ^ x.ex := by
  have : (0 : ℝ) ≤ x.mant * 2 ^ x.ex := by have := zpow_pos (by norm_num : (0:ℝ) < 2) x.ex; positivity
  rw [toReal_num]; cases x.sign <;> simp [signR, abs_of_nonneg this]

/-- **`fmod` is exact**: the remainder of `|x|` by `|y|`, with the sign of `x`. -/
theorem fmod_exact {x y : Located} (hy : (Ext.num y).IsExact) :
    (fmod (.num x) (.num y)).IsExact ∧
    (fmod (.num x) (.num y)).toReal =
      signR x.sign * (|(Ext.num x).toReal| -
        ⌊|(Ext.num x).toReal| / |(Ext.num y).toReal|⌋₊ * |(Ext.num y).toReal|) := by
  simp only [IsExact] at hy
  simp only [fmod]
  refine ⟨(ofDyadic_exact _ _ _).1, ?_⟩
  rw [(ofDyadic_exact _ _ _).2, abs_toReal_num, abs_toReal_num]
  set e0 := min x.ex y.ex
  set A := x.mant <<< (x.ex - e0).toNat
  set B := y.mant <<< (y.ex - e0).toNat
  have hp : (0 : ℝ) < 2 ^ e0 := zpow_pos (by norm_num) _
  have hA : (A : ℝ) * 2 ^ e0 = x.mant * 2 ^ x.ex := shift_nat_toReal _ _ _ (min_le_left _ _)
  have hB : (B : ℝ) * 2 ^ e0 = y.mant * 2 ^ y.ex := shift_nat_toReal _ _ _ (min_le_right _ _)
  have hBpos : 0 < B := by
    simp only [B, Nat.shiftLeft_eq]; exact Nat.mul_pos hy.2 (Nat.two_pow_pos _)
  rw [← hA, ← hB, signed_cast]
  have hdiv : (A : ℝ) * 2 ^ e0 / (B * 2 ^ e0) = (A : ℝ) / B := by field_simp
  rw [hdiv, Nat.floor_div_eq_div (A) (B)]
  have hmod : ((A % B : ℕ) : ℝ) = A - (A / B : ℕ) * B := by
    have := Nat.div_add_mod A B
    rw [eq_sub_iff_add_eq]; exact_mod_cast (by rw [Nat.mul_comm]; omega : A % B + A / B * B = A)
  rw [hmod]; ring

/-- **Rounding to an integral value** stands for the rounded integer, with the sign kept. -/
theorem roundToIntegral_exact (mode : Mode) {x : Located} (hx : (Ext.num x).IsExact) :
    (roundToIntegral mode (.num x)).IsExact ∧
    (roundToIntegral mode (.num x)).toReal =
      signR x.sign * gridRound mode x.sign |(Ext.num x).toReal| := by
  simp only [IsExact] at hx
  have hl : x.loc.Locates x.mant (|(Ext.num x).toReal| / 2 ^ x.ex) := by
    rw [hx.1, abs_toReal_num]; simp only [Loc.Locates]
    field_simp
  have hr := roundAt_eq mode 0 x hl (Or.inr hx.1)
  simp only [zpow_zero, div_one] at hr
  simp only [roundToIntegral]
  split
  · next h =>
    refine ⟨hx, ?_⟩
    -- already an integer: it rounds to itself
    have : |(Ext.num x).toReal| = ((x.mant <<< x.ex.toNat : ℕ) : ℝ) := by
      rw [abs_toReal_num, Nat.shiftLeft_eq]; push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg h]
    rw [this, gridRound_natCast, ← this, abs_toReal_num, toReal_num]
    ring
  · next h =>
    rw [← hr]
    split
    · next h0 => simp [IsExact, toReal, h0]
    · next h0 =>
      refine ⟨⟨rfl, Nat.pos_of_ne_zero h0⟩, ?_⟩
      simp [toReal, Located.toReal]

end Ext

end Aeneas.Std.IEEE
