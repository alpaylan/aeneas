module
public import Aeneas.Std.Float.IEEE.Compare
public import Aeneas.Std.Float.Lemmas.Fields
@[expose] public section

/-!
# Laws of the IEEE comparison (lemma library A)

`compare x y` is `none` exactly when an operand is a NaN, and otherwise compares the integer
`orderKey`s. So the order laws hold *on non-NaN operands only*, and every law below says so:
there is no trichotomy and no reflexivity on NaN (`compare_self` needs `x.isNaN = false`).
`orderKey` identifies the two zeros and nothing else (`orderKey_eq_iff`), so IEEE equality is
representation equality up to the sign of zero (`compare_eq_some_eq_iff`).
-/

namespace Aeneas.Std.IEEE.IEEEFloat

variable {e m : Nat}

/-! ## `orderKey` -/

/-- The magnitude field: the pattern without its sign bit. -/
def mag (x : IEEEFloat e m) : Nat := x.toNat % 2 ^ (e + m)

theorem orderKey_eq (x : IEEEFloat e m) : x.orderKey = if x.sign then -(x.mag : Int) else x.mag := rfl

theorem mag_eq (x : IEEEFloat e m) : x.mag = x.biasedExp * 2 ^ m + x.frac := toNat_mod x

/-- The magnitude field is zero exactly for the two zeros. -/
theorem mag_eq_zero_iff (x : IEEEFloat e m) : x.mag = 0 ↔ x.isZero = true := by
  rw [mag_eq]; unfold isZero
  have := Nat.two_pow_pos m
  constructor
  · intro h
    have h1 : x.frac = 0 := by omega
    have h2 : x.biasedExp = 0 := by
      rcases Nat.eq_zero_or_pos x.biasedExp with h' | h'
      · exact h'
      · have : 2 ^ m ≤ x.biasedExp * 2 ^ m := Nat.le_mul_of_pos_left _ h'
        omega
    simp [h1, h2]
  · intro h; simp at h; rw [h.1, h.2]; simp

@[simp] theorem mag_zero (s : Bool) : (zero (e := e) (m := m) s).mag = 0 :=
  (mag_eq_zero_iff _).2 (isZero_zero s)

theorem mag_neg (x : IEEEFloat e m) : x.neg.mag = x.mag := (sameMag_neg x).toNat_mod
theorem mag_abs (x : IEEEFloat e m) : x.abs.mag = x.mag := (sameMag_abs x).toNat_mod
theorem mag_copySign (x y : IEEEFloat e m) : (x.copySign y).mag = x.mag := (sameMag_copySign x y).toNat_mod

/-- A pattern is its sign and magnitude. -/
theorem eq_of_mag {x y : IEEEFloat e m} (hs : x.sign = y.sign) (hm : x.mag = y.mag) : x = y := by
  rw [mag_eq, mag_eq] at hm
  rw [← toNat_inj, toNat_eq_fields x, toNat_eq_fields y, hs]; omega

theorem orderKey_neg (x : IEEEFloat e m) : x.neg.orderKey = -x.orderKey := by
  rw [orderKey_eq, orderKey_eq, mag_neg, sign_neg]; cases x.sign <;> simp

theorem orderKey_abs (x : IEEEFloat e m) : x.abs.orderKey = x.mag := by
  rw [orderKey_eq, mag_abs, sign_abs]; rfl

theorem orderKey_nonneg_of_sign {x : IEEEFloat e m} (h : x.sign = false) : 0 ≤ x.orderKey := by
  rw [orderKey_eq, h]; simp

theorem orderKey_nonpos_of_sign {x : IEEEFloat e m} (h : x.sign = true) : x.orderKey ≤ 0 := by
  rw [orderKey_eq, h]; simp

/-- **`orderKey` identifies the two zeros and nothing else.** -/
theorem orderKey_eq_iff {x y : IEEEFloat e m} :
    x.orderKey = y.orderKey ↔ x = y ∨ (x.isZero = true ∧ y.isZero = true) := by
  constructor
  · intro h
    rw [orderKey_eq, orderKey_eq] at h
    cases hx : x.sign <;> cases hy : y.sign <;> simp only [hx, hy] at h <;> simp at h
    · exact .inl (eq_of_mag (by rw [hx, hy]) (by omega))
    · exact .inr ⟨(mag_eq_zero_iff x).1 (by omega), (mag_eq_zero_iff y).1 (by omega)⟩
    · exact .inr ⟨(mag_eq_zero_iff x).1 (by omega), (mag_eq_zero_iff y).1 (by omega)⟩
    · exact .inl (eq_of_mag (by rw [hx, hy]) (by omega))
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [orderKey_eq, orderKey_eq, (mag_eq_zero_iff x).2 hx, (mag_eq_zero_iff y).2 hy]
      cases x.sign <;> cases y.sign <;> rfl

/-! ## `compare` -/

private theorem compare_neg_neg (a b : Int) : Ord.compare (-a) (-b) = Ord.compare b a := by
  rcases Int.lt_trichotomy a b with h | h | h
  · rw [Int.compare_eq_gt.mpr (by omega), Int.compare_eq_gt.mpr h]
  · subst h; simp
  · rw [Int.compare_eq_lt.mpr (by omega), Int.compare_eq_lt.mpr h]

theorem compare_of_isNaN_left {x : IEEEFloat e m} (h : x.isNaN = true) (y : IEEEFloat e m) :
    compare x y = none := by simp [compare, h]

theorem compare_of_isNaN_right (x : IEEEFloat e m) {y : IEEEFloat e m} (h : y.isNaN = true) :
    compare x y = none := by simp [compare, h]

theorem compare_of_not_isNaN {x y : IEEEFloat e m} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    compare x y = some (Ord.compare x.orderKey y.orderKey) := by simp [compare, hx, hy]

/-- Unordered exactly when an operand is a NaN. -/
theorem compare_eq_none_iff {x y : IEEEFloat e m} :
    compare x y = none ↔ x.isNaN = true ∨ y.isNaN = true := by
  unfold compare; cases x.isNaN <;> cases y.isNaN <;> simp

/-- Swapping the operands swaps the answer. -/
theorem compare_swap (x y : IEEEFloat e m) : compare y x = (compare x y).map Ordering.swap := by
  unfold compare
  cases x.isNaN <;> cases y.isNaN <;> simp [Int.compare_swap]

/-- Reflexivity, for non-NaN values only. -/
theorem compare_self {x : IEEEFloat e m} (h : x.isNaN = false) : compare x x = some .eq := by
  simp [compare, h]

/-- **IEEE equality** is representation equality up to the sign of zero. -/
theorem compare_eq_some_eq_iff {x y : IEEEFloat e m} :
    compare x y = some .eq ↔
      x.isNaN = false ∧ y.isNaN = false ∧ (x = y ∨ (x.isZero = true ∧ y.isZero = true)) := by
  unfold compare
  cases hx : x.isNaN <;> cases hy : y.isNaN <;> simp [orderKey_eq_iff]

theorem compare_eq_some_lt_iff {x y : IEEEFloat e m} :
    compare x y = some .lt ↔ x.isNaN = false ∧ y.isNaN = false ∧ x.orderKey < y.orderKey := by
  unfold compare
  cases hx : x.isNaN <;> cases hy : y.isNaN <;> simp [Int.compare_eq_lt]

theorem compare_eq_some_gt_iff {x y : IEEEFloat e m} :
    compare x y = some .gt ↔ x.isNaN = false ∧ y.isNaN = false ∧ y.orderKey < x.orderKey := by
  unfold compare
  cases hx : x.isNaN <;> cases hy : y.isNaN <;> simp [Int.compare_eq_gt]

/-- Trichotomy holds on non-NaN operands, and only there. -/
theorem compare_isSome_iff {x y : IEEEFloat e m} :
    (compare x y).isSome ↔ x.isNaN = false ∧ y.isNaN = false := by
  unfold compare; cases x.isNaN <;> cases y.isNaN <;> simp

/-- Negating both operands reverses the order. -/
theorem compare_neg (x y : IEEEFloat e m) : compare x.neg y.neg = compare y x := by
  unfold compare
  simp only [isNaN_neg, orderKey_neg]
  cases x.isNaN <;> cases y.isNaN <;> simp [compare_neg_neg]

end Aeneas.Std.IEEE.IEEEFloat
