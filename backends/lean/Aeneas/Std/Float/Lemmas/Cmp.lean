module
public import Aeneas.Std.Float.Lemmas.Compare
public import Aeneas.Std.Float.Lemmas.Sign
@[expose] public section

/-!
# Laws of Rust's float comparisons (lemma library A)

`==`, `<`, `<=`, `>`, `>=` and `partial_cmp` are the IEEE comparison of `Lemmas/Compare.lean`
read through `toCore`. The laws hold without trichotomy: every operator is `false` when an
operand is a NaN (`*_of_isNaN_*`), `==` is reflexive only on non-NaN values, and `x < y`
failing does not give `y <= x` unless both are non-NaN (`not_lt_iff`). The strict orders are
irreflexive and transitive everywhere, and `<=` is transitive.

`x >= 0` does *not* give `x.abs() = x` as values: `-0.0 >= 0.0` holds while `(-0.0).abs()` is
`+0.0`. `abs_of_ge_zero` states what is true: `x.abs() == x`, and `x.abs() = x` unless `x` is
`-0.0` (`abs_eq_self_of_ge_zero`).
-/

namespace Aeneas.Std.FScalar

open IEEE

variable {ty : FScalarTy}

/-! ## The comparison in terms of the core -/

theorem partialCmp_eq (x y : FScalar ty) : partialCmp x y = IEEEFloat.compare x.toCore y.toCore := rfl

theorem eq_iff_partialCmp {x y : FScalar ty} : eq x y = true ↔ partialCmp x y = some .eq := by
  simp [eq]
theorem lt_iff_partialCmp {x y : FScalar ty} : lt x y = true ↔ partialCmp x y = some .lt := by
  simp [lt]
theorem gt_iff_partialCmp {x y : FScalar ty} : gt x y = true ↔ partialCmp x y = some .gt := by
  simp [gt]

/-- The key a non-NaN value is ordered by. -/
abbrev key (x : FScalar ty) : Int := x.toCore.orderKey

theorem eq_iff {x y : FScalar ty} :
    eq x y = true ↔ x.isNaN = false ∧ y.isNaN = false ∧ x.key = y.key := by
  rw [eq_iff_partialCmp, partialCmp_eq, IEEEFloat.compare_eq_some_eq_iff, IEEEFloat.orderKey_eq_iff]
  rfl

theorem lt_iff {x y : FScalar ty} :
    lt x y = true ↔ x.isNaN = false ∧ y.isNaN = false ∧ x.key < y.key := by
  rw [lt_iff_partialCmp, partialCmp_eq, IEEEFloat.compare_eq_some_lt_iff]; rfl

theorem gt_iff_lt {x y : FScalar ty} : gt x y = lt y x := by
  rw [Bool.eq_iff_iff, gt_iff_partialCmp, lt_iff_partialCmp, partialCmp_eq, partialCmp_eq,
    IEEEFloat.compare_swap]
  cases IEEEFloat.compare y.toCore x.toCore with
  | none => simp
  | some o => cases o <;> simp [Ordering.swap]

theorem le_iff {x y : FScalar ty} :
    le x y = true ↔ x.isNaN = false ∧ y.isNaN = false ∧ x.key ≤ y.key := by
  simp only [le, Bool.or_eq_true, lt_iff, eq_iff]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    rcases Int.lt_or_eq_of_le h3 with h | h
    · exact .inl ⟨h1, h2, h⟩
    · exact .inr ⟨h1, h2, h⟩

theorem eq_comm (x y : FScalar ty) : eq x y = eq y x := by
  rw [Bool.eq_iff_iff, eq_iff, eq_iff]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩

theorem ge_iff_le {x y : FScalar ty} : ge x y = le y x := by
  simp only [ge, le, gt_iff_lt, eq_comm x y]

theorem ne_eq_not (x y : FScalar ty) : ne x y = !eq x y := rfl

/-! ## NaN is unordered -/

theorem partialCmp_eq_none_iff {x y : FScalar ty} :
    partialCmp x y = none ↔ x.isNaN = true ∨ y.isNaN = true := IEEEFloat.compare_eq_none_iff

theorem eq_of_isNaN_left {x : FScalar ty} (h : x.isNaN = true) (y : FScalar ty) : eq x y = false := by
  rw [Bool.eq_false_iff]; intro h'; simp [eq_iff, h] at h'
theorem eq_of_isNaN_right (x : FScalar ty) {y : FScalar ty} (h : y.isNaN = true) : eq x y = false := by
  rw [eq_comm]; exact eq_of_isNaN_left h x
theorem lt_of_isNaN_left {x : FScalar ty} (h : x.isNaN = true) (y : FScalar ty) : lt x y = false := by
  rw [Bool.eq_false_iff]; intro h'; simp [lt_iff, h] at h'
theorem lt_of_isNaN_right (x : FScalar ty) {y : FScalar ty} (h : y.isNaN = true) : lt x y = false := by
  rw [Bool.eq_false_iff]; intro h'; simp [lt_iff, h] at h'
theorem le_of_isNaN_left {x : FScalar ty} (h : x.isNaN = true) (y : FScalar ty) : le x y = false := by
  rw [Bool.eq_false_iff]; intro h'; simp [le_iff, h] at h'
theorem le_of_isNaN_right (x : FScalar ty) {y : FScalar ty} (h : y.isNaN = true) : le x y = false := by
  rw [Bool.eq_false_iff]; intro h'; simp [le_iff, h] at h'
theorem ne_of_isNaN_left {x : FScalar ty} (h : x.isNaN = true) (y : FScalar ty) : ne x y = true := by
  simp [ne_eq_not, eq_of_isNaN_left h]

/-- `x == x` is `!x.is_nan()`. -/
theorem eq_self (x : FScalar ty) : eq x x = !x.isNaN := by
  cases h : x.isNaN
  · simp [eq_iff, h]
  · exact eq_of_isNaN_left h x

/-- `is_nan` is `x != x`, which is the model's NaN-ness. -/
theorem isNan_eq (x : FScalar ty) : isNan x = x.isNaN := by
  simp [isNan, ne_eq_not, eq_self]

/-! ## Order laws (no trichotomy) -/

theorem lt_irrefl (x : FScalar ty) : lt x x = false := by
  rw [Bool.eq_false_iff]; intro h; simp [lt_iff] at h

theorem lt_asymm {x y : FScalar ty} (h : lt x y = true) : lt y x = false := by
  rw [Bool.eq_false_iff]; intro h'
  obtain ⟨-, -, h⟩ := lt_iff.1 h; obtain ⟨-, -, h'⟩ := lt_iff.1 h'; omega

theorem lt_trans {x y z : FScalar ty} (h1 : lt x y = true) (h2 : lt y z = true) : lt x z = true := by
  obtain ⟨a, -, h1⟩ := lt_iff.1 h1; obtain ⟨-, b, h2⟩ := lt_iff.1 h2
  exact lt_iff.2 ⟨a, b, by omega⟩

theorem le_trans {x y z : FScalar ty} (h1 : le x y = true) (h2 : le y z = true) : le x z = true := by
  obtain ⟨a, -, h1⟩ := le_iff.1 h1; obtain ⟨-, b, h2⟩ := le_iff.1 h2
  exact le_iff.2 ⟨a, b, by omega⟩

theorem lt_of_lt_of_le {x y z : FScalar ty} (h1 : lt x y = true) (h2 : le y z = true) : lt x z = true := by
  obtain ⟨a, -, h1⟩ := lt_iff.1 h1; obtain ⟨-, b, h2⟩ := le_iff.1 h2
  exact lt_iff.2 ⟨a, b, by omega⟩

theorem lt_of_le_of_lt {x y z : FScalar ty} (h1 : le x y = true) (h2 : lt y z = true) : lt x z = true := by
  obtain ⟨a, -, h1⟩ := le_iff.1 h1; obtain ⟨-, b, h2⟩ := lt_iff.1 h2
  exact lt_iff.2 ⟨a, b, by omega⟩

theorem le_of_lt {x y : FScalar ty} (h : lt x y = true) : le x y = true := by
  obtain ⟨a, b, h⟩ := lt_iff.1 h; exact le_iff.2 ⟨a, b, by omega⟩

theorem le_of_eq {x y : FScalar ty} (h : eq x y = true) : le x y = true := by
  obtain ⟨a, b, h⟩ := eq_iff.1 h; exact le_iff.2 ⟨a, b, by omega⟩

theorem eq_trans {x y z : FScalar ty} (h1 : eq x y = true) (h2 : eq y z = true) : eq x z = true := by
  obtain ⟨a, -, h1⟩ := eq_iff.1 h1; obtain ⟨-, b, h2⟩ := eq_iff.1 h2
  exact eq_iff.2 ⟨a, b, by omega⟩

theorem le_antisymm {x y : FScalar ty} (h1 : le x y = true) (h2 : le y x = true) : eq x y = true := by
  obtain ⟨a, b, h1⟩ := le_iff.1 h1; obtain ⟨-, -, h2⟩ := le_iff.1 h2
  exact eq_iff.2 ⟨a, b, by omega⟩

/-- `!(x < y)` is `y <= x` **or** an operand is a NaN. -/
theorem not_lt_iff {x y : FScalar ty} :
    lt x y = false ↔ le y x = true ∨ x.isNaN = true ∨ y.isNaN = true := by
  rw [Bool.eq_false_iff, ne_eq, lt_iff, le_iff]
  cases x.isNaN <;> cases y.isNaN <;> simp

/-- Trichotomy, for non-NaN operands. -/
theorem trichotomy {x y : FScalar ty} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    lt x y = true ∨ eq x y = true ∨ lt y x = true := by
  simp only [lt_iff, eq_iff, hx, hy, true_and]; omega

/-! ## Negation reverses the order -/

theorem key_neg {x : FScalar ty} (hx : x.isNaN = false) : (neg x).key = -x.key := by
  cases x with
  | bits b => exact IEEEFloat.orderKey_neg b
  | nan => simp at hx

theorem lt_neg (x y : FScalar ty) : lt (neg x) (neg y) = lt y x := by
  rw [Bool.eq_iff_iff, lt_iff, lt_iff, isNaN_neg, isNaN_neg]
  constructor
  · rintro ⟨hx, hy, h⟩; rw [key_neg hx, key_neg hy] at h; exact ⟨hy, hx, by omega⟩
  · rintro ⟨hy, hx, h⟩; rw [key_neg hx, key_neg hy]; exact ⟨hx, hy, by omega⟩

theorem eq_neg (x y : FScalar ty) : eq (neg x) (neg y) = eq x y := by
  rw [Bool.eq_iff_iff, eq_iff, eq_iff, isNaN_neg, isNaN_neg]
  constructor
  · rintro ⟨hx, hy, h⟩; rw [key_neg hx, key_neg hy] at h; exact ⟨hx, hy, by omega⟩
  · rintro ⟨hx, hy, h⟩; rw [key_neg hx, key_neg hy]; exact ⟨hx, hy, by omega⟩

/-! ## Zero and the absolute value -/

/-- `0.0`, as the literal `0.0` and as `FScalar.zero`. -/
theorem zero_eq (ty : FScalarTy) : zero ty = .bits (IEEEFloat.zero false) := by
  cases ty <;> rfl

theorem key_zero (ty : FScalarTy) : (zero ty).key = 0 := by cases ty <;> rfl

theorem isNaN_zero (ty : FScalarTy) : (zero ty).isNaN = false := by cases ty <;> rfl

/-- The absolute value of a non-NaN value is `>= 0`. -/
theorem abs_ge_zero {x : FScalar ty} (hx : x.isNaN = false) : ge (abs x) (zero ty) = true := by
  rw [ge_iff_le, le_iff, key_zero, isNaN_abs, isNaN_zero]
  cases x with
  | bits b =>
    refine ⟨rfl, hx, ?_⟩
    show (0 : Int) ≤ b.abs.orderKey
    rw [IEEEFloat.orderKey_abs]; omega
  | nan => simp at hx

theorem key_abs_of_ge_zero {x : FScalar ty} (h : ge x (zero ty) = true) : (abs x).key = x.key := by
  rw [ge_iff_le, le_iff, key_zero] at h
  cases x with
  | bits b =>
    show b.abs.orderKey = b.orderKey
    rw [IEEEFloat.orderKey_abs, IEEEFloat.orderKey_eq]
    cases hs : b.sign
    · rfl
    · have := h.2.2; rw [show (FScalar.bits b).key = b.orderKey from rfl, IEEEFloat.orderKey_eq, hs] at this
      simp at this; omega
  | nan => simp at h

/-- **`x >= 0` gives `x.abs() == x`.** (Not `x.abs() = x`: see `abs_eq_self_of_ge_zero`.) -/
theorem abs_of_ge_zero {x : FScalar ty} (h : ge x (zero ty) = true) : eq (abs x) x = true := by
  have hx : x.isNaN = false := by
    rw [ge_iff_le, le_iff] at h; exact h.2.1
  rw [eq_iff, isNaN_abs, key_abs_of_ge_zero h]; exact ⟨hx, hx, rfl⟩

/-- `x >= 0` gives `x.abs() = x` as values, unless `x` is `-0.0`. -/
theorem abs_eq_self_of_ge_zero {x : FScalar ty} (h : ge x (zero ty) = true) :
    abs x = x ∨ x = neg (zero ty) := by
  cases x with
  | nan => simp [ge_iff_le, le_iff] at h
  | bits b =>
    cases hs : b.sign
    · exact .inl (abs_of_sign hs)
    · right
      rw [ge_iff_le, le_iff, key_zero] at h
      have hk := h.2.2
      rw [show (FScalar.bits b).key = b.orderKey from rfl, IEEEFloat.orderKey_eq, hs] at hk
      simp at hk
      have h0 : b.mag = 0 := by omega
      rw [zero_eq, neg_bits]; congr 1
      exact IEEEFloat.eq_of_mag (by rw [hs, IEEEFloat.sign_neg, IEEEFloat.sign_zero]; rfl)
        (by rw [h0, IEEEFloat.mag_neg, IEEEFloat.mag_zero])

/-- `x > 0` gives `x.abs() = x`. -/
theorem abs_of_gt_zero {x : FScalar ty} (h : gt x (zero ty) = true) : abs x = x := by
  rcases abs_eq_self_of_ge_zero (x := x) (by rw [ge, h]; rfl) with h' | h'
  · exact h'
  · subst h'; rw [gt_iff_lt, lt_iff] at h
    have := h.2.2; rw [key_zero, key_neg (isNaN_zero ty), key_zero] at this; omega

end Aeneas.Std.FScalar
