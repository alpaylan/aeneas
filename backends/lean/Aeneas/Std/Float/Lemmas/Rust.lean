module
public import Aeneas.Std.Float.Rust
public import Aeneas.Std.Float.Lemmas.Core
@[expose] public section

/-!
# Algebra of Rust float values (lemma library A, DESIGN.md §9 M4)

General facts about `FScalar ty`, for every Rust float type, proved from the decode-level lemmas
of `Lemmas/Core.lean`:

- **NaN.** `nan` is a NaN; `bits x` is one iff `x` is a NaN pattern; an arithmetic result is `nan`
  iff the core returns a NaN (`isNaN_ofCore`).
- **Comparisons are an integer order on non-NaN values, and nothing on NaN.** Every comparison
  reads the key `x.key` (`lt_iff`, `le_iff`, `eq_iff`, …). So `<` is irreflexive and transitive,
  `==` is an equivalence on non-NaN values (identifying `+0.0` and `-0.0`), the order is total on
  non-NaN values (`lt_or_eq_or_gt`), and every comparison with a NaN is `false` (`lt_nan_left`,
  …). There is no trichotomy: `x.isNaN = false` is a hypothesis wherever it is needed.
- **Sign operations.** `neg` is an involution that reverses the order; `abs` is idempotent and
  non-negative. `x ≥ 0 → abs x = x` holds **except at `-0.0`**, which satisfies `-0.0 ≥ 0.0` and
  has `abs (-0.0) = +0.0`: the exact statements are `abs_of_gt_zero`, `abs_of_ge_zero` (`abs x = x`
  or `x = -0.0`) and `eq_abs_of_ge_zero` (IEEE-equal). `abs_of_lt_zero`: `x < 0 → abs x = -x`.
- **Casts.** A cast keeps NaN-ness (`isNaN_cast`) and the sign of a non-NaN value
  (`signBit_cast`); a cast to the same type is the identity on non-NaN values (`cast_self`); an
  integer is never a NaN (`isNaN_ofInt`).
- **Float → integer.** `toIntSat` is `0` on a NaN, lies within the bounds (`toIntSat_mem`), and
  agrees with `toIntUnchecked` wherever that is defined (`toIntSat_of_toIntUnchecked`), which is
  exactly for finite values with truncation in range (`toIntUnchecked_ne_undef_iff`).
-/

namespace Aeneas.Std

namespace FScalarTy

theorem one_le_e (ty : FScalarTy) : 1 ≤ ty.e := by cases ty <;> decide
theorem one_le_m' (ty : FScalarTy) : 1 ≤ ty.m := by cases ty <;> decide

end FScalarTy

namespace FScalar

open IEEE IEEEFloat

variable {ty : FScalarTy}

/-! ## NaN -/

@[simp] theorem toCore_bits (x : IEEEFloat ty.e ty.m) : (bits x : FScalar ty).toCore = x := rfl
@[simp] theorem toCore_nan : (nan : FScalar ty).toCore = qnan := rfl

@[simp] theorem isNaN_bits (x : IEEEFloat ty.e ty.m) : (bits x : FScalar ty).isNaN = x.isNaN := rfl
@[simp] theorem isNaN_nan : (nan : FScalar ty).isNaN = true := qnan_isNaN ty.one_le_m'

theorem isNaN_ofCore (c : IEEEFloat ty.e ty.m) : (ofCore c).isNaN = c.isNaN := by
  unfold ofCore; split <;> simp_all

theorem ofCore_of_not_isNaN {c : IEEEFloat ty.e ty.m} (h : c.isNaN = false) : ofCore c = bits c := by
  simp [ofCore, h]

theorem ofCore_toCore {x : FScalar ty} (h : x.isNaN = false) : ofCore x.toCore = x := by
  cases x with
  | bits b => exact ofCore_of_not_isNaN h
  | nan => simp at h

theorem eq_nan_or_bits (x : FScalar ty) (h : x.isNaN = false) : ∃ b, x = bits b ∧ b.isNaN = false := by
  cases x with
  | bits b => exact ⟨b, rfl, h⟩
  | nan => simp at h

/-! ## Comparisons: an integer key on non-NaN values -/

/-- The integer whose order is the IEEE order of a non-NaN value; `0` for both zeros. -/
def key (x : FScalar ty) : Int := x.toCore.orderKey

theorem partialCmp_of_not_nan {x y : FScalar ty} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    partialCmp x y = some (Ord.compare x.key y.key) := compare_of_not_nan hx hy

theorem partialCmp_eq_none_iff {x y : FScalar ty} :
    partialCmp x y = none ↔ x.isNaN = true ∨ y.isNaN = true := compare_eq_none_iff

theorem partialCmp_swap (x y : FScalar ty) : partialCmp y x = (partialCmp x y).map Ordering.swap :=
  compare_swap _ _

/-- The common shape of the comparison lemmas below. -/
private theorem cmp_iff {x y : FScalar ty} {o : Ordering} {P : Int → Int → Prop}
    (hP : ∀ a b : Int, Ord.compare a b = o ↔ P a b) :
    (partialCmp x y == some o) = true ↔ x.isNaN = false ∧ y.isNaN = false ∧ P x.key y.key := by
  change (IEEEFloat.compare x.toCore y.toCore == some o) = true ↔
    x.toCore.isNaN = false ∧ y.toCore.isNaN = false ∧ P x.key y.key
  cases hx : x.toCore.isNaN <;> cases hy : y.toCore.isNaN
  · rw [compare_of_not_nan hx hy]; simp [key, hP]
  · rw [compare_of_nan_right _ hy]; simp
  · rw [compare_of_nan_left hx]; simp
  · rw [compare_of_nan_left hx]; simp

theorem lt_iff {x y : FScalar ty} :
    lt x y = true ↔ x.isNaN = false ∧ y.isNaN = false ∧ x.key < y.key :=
  cmp_iff fun _ _ => compare_lt_iff_lt

theorem gt_iff {x y : FScalar ty} :
    gt x y = true ↔ x.isNaN = false ∧ y.isNaN = false ∧ y.key < x.key :=
  cmp_iff fun _ _ => compare_gt_iff_gt

theorem eq_iff {x y : FScalar ty} :
    eq x y = true ↔ x.isNaN = false ∧ y.isNaN = false ∧ x.key = y.key :=
  cmp_iff fun _ _ => compare_eq_iff_eq

theorem le_iff {x y : FScalar ty} :
    le x y = true ↔ x.isNaN = false ∧ y.isNaN = false ∧ x.key ≤ y.key := by
  unfold le; rw [Bool.or_eq_true, lt_iff, eq_iff]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    rcases Int.lt_or_eq_of_le h3 with h | h
    · exact .inl ⟨h1, h2, h⟩
    · exact .inr ⟨h1, h2, h⟩

theorem ge_iff {x y : FScalar ty} :
    ge x y = true ↔ x.isNaN = false ∧ y.isNaN = false ∧ y.key ≤ x.key := by
  unfold ge; rw [Bool.or_eq_true, gt_iff, eq_iff]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    rcases Int.lt_or_eq_of_le h3 with h | h
    · exact .inl ⟨h1, h2, h⟩
    · exact .inr ⟨h1, h2, h.symm⟩

theorem gt_eq_lt (x y : FScalar ty) : gt x y = lt y x := by
  apply Bool.eq_iff_iff.mpr; rw [gt_iff, lt_iff]; tauto

theorem ge_eq_le (x y : FScalar ty) : ge x y = le y x := by
  apply Bool.eq_iff_iff.mpr; rw [ge_iff, le_iff]; tauto

theorem ne_eq_not_eq (x y : FScalar ty) : ne x y = !eq x y := rfl

/-! ### NaN is unordered -/

theorem lt_nan_left {x : FScalar ty} (hx : x.isNaN = true) (y : FScalar ty) : lt x y = false := by
  cases h : lt x y; · rfl
  · simp [lt_iff, hx] at h
theorem lt_nan_right (x : FScalar ty) {y : FScalar ty} (hy : y.isNaN = true) : lt x y = false := by
  cases h : lt x y; · rfl
  · simp [lt_iff, hy] at h
theorem le_nan_left {x : FScalar ty} (hx : x.isNaN = true) (y : FScalar ty) : le x y = false := by
  cases h : le x y; · rfl
  · simp [le_iff, hx] at h
theorem le_nan_right (x : FScalar ty) {y : FScalar ty} (hy : y.isNaN = true) : le x y = false := by
  cases h : le x y; · rfl
  · simp [le_iff, hy] at h
theorem eq_nan_left {x : FScalar ty} (hx : x.isNaN = true) (y : FScalar ty) : eq x y = false := by
  cases h : eq x y; · rfl
  · simp [eq_iff, hx] at h
theorem eq_nan_right (x : FScalar ty) {y : FScalar ty} (hy : y.isNaN = true) : eq x y = false := by
  cases h : eq x y; · rfl
  · simp [eq_iff, hy] at h

/-- `x == x` holds exactly when `x` is not a NaN. -/
theorem eq_self_iff {x : FScalar ty} : eq x x = true ↔ x.isNaN = false := by simp [eq_iff]

/-- `isNan` (Rust's `self != self`) is NaN-ness. -/
theorem isNan_eq (x : FScalar ty) : isNan x = x.isNaN := by
  unfold isNan ne; cases h : x.isNaN
  · simp [eq_self_iff.mpr h]
  · simp [eq_nan_left h]

/-! ### Order laws (on non-NaN values) -/

theorem lt_irrefl (x : FScalar ty) : lt x x = false := by
  cases h : lt x x; · rfl
  · simp [lt_iff] at h

theorem lt_asymm {x y : FScalar ty} (h : lt x y = true) : lt y x = false := by
  cases h' : lt y x; · rfl
  · rw [lt_iff] at h h'; omega

theorem lt_trans {x y z : FScalar ty} (h1 : lt x y = true) (h2 : lt y z = true) : lt x z = true := by
  rw [lt_iff] at *; exact ⟨h1.1, h2.2.1, by omega⟩

theorem le_trans {x y z : FScalar ty} (h1 : le x y = true) (h2 : le y z = true) : le x z = true := by
  rw [le_iff] at *; exact ⟨h1.1, h2.2.1, by omega⟩

theorem lt_of_lt_of_le {x y z : FScalar ty} (h1 : lt x y = true) (h2 : le y z = true) : lt x z = true := by
  rw [lt_iff] at *; rw [le_iff] at h2; exact ⟨h1.1, h2.2.1, by omega⟩

theorem lt_of_le_of_lt {x y z : FScalar ty} (h1 : le x y = true) (h2 : lt y z = true) : lt x z = true := by
  rw [lt_iff] at *; rw [le_iff] at h1; exact ⟨h1.1, h2.2.1, by omega⟩

theorem le_of_lt {x y : FScalar ty} (h : lt x y = true) : le x y = true := by
  unfold le; simp [h]

theorem le_refl_iff {x : FScalar ty} : le x x = true ↔ x.isNaN = false := by simp [le_iff]

theorem eq_comm (x y : FScalar ty) : eq x y = eq y x := by
  apply Bool.eq_iff_iff.mpr; rw [eq_iff, eq_iff]; constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3.symm⟩)

theorem eq_trans {x y z : FScalar ty} (h1 : eq x y = true) (h2 : eq y z = true) : eq x z = true := by
  rw [eq_iff] at *; exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

/-- On non-NaN values the order is total. -/
theorem lt_or_eq_or_gt {x y : FScalar ty} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    lt x y = true ∨ eq x y = true ∨ lt y x = true := by
  simp only [lt_iff, eq_iff, hx, hy, true_and]; omega

/-- On non-NaN values, not `x < y` is `y ≤ x`. Without the hypotheses it is false: every
comparison with a NaN is false. -/
theorem not_lt_iff_le {x y : FScalar ty} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    lt x y = false ↔ le y x = true := by
  rw [← Bool.not_eq_true, lt_iff, le_iff]; simp [hx, hy]

/-- IEEE equality is representation equality up to the sign of zero. -/
theorem eq_true_iff {x y : FScalar ty} :
    eq x y = true ↔ x.isNaN = false ∧ y.isNaN = false ∧
      (x.toCore = y.toCore ∨ (x.toCore.isZero = true ∧ y.toCore.isZero = true)) := by
  rw [eq_iff, key, key, orderKey_eq_orderKey_iff]

/-- Two non-NaN values that are IEEE-equal but distinct are the two zeros. -/
theorem eq_zeros_of_eq_of_ne {x y : FScalar ty} (h : eq x y = true) (hne : x ≠ y) :
    x.toCore.isZero = true ∧ y.toCore.isZero = true := by
  rcases (eq_true_iff.mp h).2.2 with h' | h'
  · obtain ⟨a, rfl, -⟩ := eq_nan_or_bits x (eq_true_iff.mp h).1
    obtain ⟨b, rfl, -⟩ := eq_nan_or_bits y (eq_true_iff.mp h).2.1
    exact absurd (congrArg bits h') hne
  · exact h'

/-! ## Signs -/

@[simp] theorem toCore_neg (x : FScalar ty) (h : x.isNaN = false) : (neg x).toCore = x.toCore.neg := by
  cases x with
  | bits b => rfl
  | nan => simp at h

@[simp] theorem neg_neg (x : FScalar ty) : neg (neg x) = x := by cases x <;> simp [neg]

@[simp] theorem isNaN_neg (x : FScalar ty) : (neg x).isNaN = x.isNaN := by cases x <;> simp [neg]

@[simp] theorem fabs_fabs (x : FScalar ty) : fabs (fabs x) = fabs x := by cases x <;> simp [fabs]
@[simp] theorem abs_abs (x : FScalar ty) : abs (abs x) = abs x := fabs_fabs x
@[simp] theorem abs_neg (x : FScalar ty) : abs (neg x) = abs x := by cases x <;> simp [abs, fabs, neg]
@[simp] theorem isNaN_abs (x : FScalar ty) : (abs x).isNaN = x.isNaN := by cases x <;> simp [abs, fabs]

theorem key_neg (x : FScalar ty) (h : x.isNaN = false) : (neg x).key = -x.key := by
  simp only [key, toCore_neg x h, orderKey_neg]

theorem key_abs (x : FScalar ty) (h : x.isNaN = false) : (abs x).key = |x.key| := by
  obtain ⟨b, rfl, -⟩ := eq_nan_or_bits x h
  exact orderKey_abs b

/-- Negation reverses the order. -/
theorem lt_neg_neg (x y : FScalar ty) : lt (neg x) (neg y) = lt y x := by
  apply Bool.eq_iff_iff.mpr
  rw [lt_iff, lt_iff, isNaN_neg, isNaN_neg]
  constructor
  · rintro ⟨h1, h2, h3⟩; rw [key_neg x h1, key_neg y h2] at h3; exact ⟨h2, h1, by omega⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨h2, h1, ?_⟩; rw [key_neg x h2, key_neg y h1]; omega

/-- `+0.0`. -/
theorem zero_eq_bits (ty : FScalarTy) : zero ty = bits (IEEEFloat.zero false) := rfl

@[simp] theorem isNaN_zero (ty : FScalarTy) : (zero ty).isNaN = false := zero_isNaN false
@[simp] theorem key_zero (ty : FScalarTy) : (zero ty).key = 0 := orderKey_zero false

/-- `-0.0`. -/
theorem neg_zero_eq_bits (ty : FScalarTy) : neg (zero ty) = bits (IEEEFloat.zero true) := by
  rw [zero_eq_bits]; exact congrArg bits (zero_neg false)

private theorem sign_false_of_key_pos {x : FScalar ty} (hx : x.isNaN = false) (h : 0 < x.key) :
    ∃ b, x = bits b ∧ b.sign = false := by
  obtain ⟨b, rfl, -⟩ := eq_nan_or_bits x hx
  exact ⟨b, rfl, (orderKey_pos_iff.mp h).1⟩

/-- `x > 0 → abs x = x`. -/
theorem abs_of_gt_zero {x : FScalar ty} (h : lt (zero ty) x = true) : abs x = x := by
  rw [lt_iff, key_zero] at h
  obtain ⟨b, rfl, hs⟩ := sign_false_of_key_pos h.2.1 h.2.2
  exact congrArg bits (abs_of_sign_false hs)

/-- `x ≥ 0 → abs x = x`, except at `-0.0` (which is `≥ 0.0`, and whose absolute value is `+0.0`). -/
theorem abs_of_ge_zero {x : FScalar ty} (h : ge x (zero ty) = true) :
    abs x = x ∨ x = neg (zero ty) := by
  rw [ge_iff, key_zero] at h
  obtain ⟨b, rfl, -⟩ := eq_nan_or_bits x h.1
  rcases orderKey_nonneg_iff.mp h.2.2 with hs | hz
  · exact .inl (congrArg bits (abs_of_sign_false hs))
  · rcases Bool.eq_false_or_eq_true b.sign with hs | hs
    · refine .inr ?_
      rw [neg_zero_eq_bits]
      congr 1
      have hm := (mag_eq_zero_iff b).mpr hz
      obtain ⟨hb, hf⟩ := mag_inj (x := b) (y := IEEEFloat.zero (e := ty.e) (m := ty.m) true)
        (by rw [hm]; simp [mag, IEEEFloat.zero])
      exact ext_fields (by simp [hs]) hb hf
    · exact .inl (congrArg bits (abs_of_sign_false hs))

/-- `x ≥ 0 → abs x == x` (IEEE equality, which identifies the zeros). -/
theorem eq_abs_of_ge_zero {x : FScalar ty} (h : ge x (zero ty) = true) : eq (abs x) x = true := by
  have hx := (ge_iff.mp h).1
  rcases abs_of_ge_zero h with h' | h'
  · rw [h']; exact eq_self_iff.mpr hx
  · rw [eq_iff, isNaN_abs, key_abs x hx]
    rw [ge_iff, key_zero] at h
    exact ⟨hx, hx, abs_of_nonneg h.2.2⟩

/-- `x < 0 → abs x = -x`. -/
theorem abs_of_lt_zero {x : FScalar ty} (h : lt x (zero ty) = true) : abs x = neg x := by
  rw [lt_iff, key_zero] at h
  obtain ⟨b, rfl, -⟩ := eq_nan_or_bits x h.1
  have hs : b.sign = true := by
    rcases Bool.eq_false_or_eq_true b.sign with hs | hs
    · exact hs
    · have h0 := orderKey_nonneg_iff.mpr (.inl hs)
      have h1 : b.orderKey < 0 := h.2.2
      omega
  exact congrArg bits (abs_of_sign_true hs)

/-- `abs x ≥ 0` for every non-NaN `x`. -/
theorem abs_ge_zero {x : FScalar ty} (h : x.isNaN = false) : ge (abs x) (zero ty) = true := by
  rw [ge_iff, key_zero, isNaN_abs, key_abs x h]; exact ⟨h, isNaN_zero ty, abs_nonneg _⟩

/-! ## `copysign` -/

theorem copysign_bits (x y : IEEEFloat ty.e ty.m) :
    copysign (bits x) (bits y) = .ok (bits (x.copySign y)) := rfl

theorem copysign_nan_left (y : FScalar ty) : copysign nan y = .ok nan := by cases y <;> rfl

/-- Copying the sign of an arithmetic NaN is a choice the model does not resolve. -/
theorem copysign_nan_right (x : IEEEFloat ty.e ty.m) : copysign (bits x) nan = .nondet := by
  simp only [copysign, choose, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
  rw [ite_eq_right]
  intro h
  have := congrArg (fun v => match v with | bits b => b.sign | nan => false) h
  simp at this

/-! ## Casts -/

@[simp] theorem cast_nan (ty' : FScalarTy) : cast ty' (nan : FScalar ty) = nan := by
  have h : (IEEEFloat.convert (e' := ty'.e) (m' := ty'.m) .rne (qnan : IEEEFloat ty.e ty.m)).isNaN = true := by
    rw [isNaN_convert ty'.one_le_e ty'.one_le_m']; exact qnan_isNaN ty.one_le_m'
  simp only [cast, toCore_nan, ofCore, h, ite_true]

/-- A cast gives a NaN exactly from a NaN. -/
@[simp] theorem isNaN_cast (ty' : FScalarTy) (x : FScalar ty) : (cast ty' x).isNaN = x.isNaN := by
  simp only [cast, isNaN_ofCore]
  exact isNaN_convert ty'.one_le_e ty'.one_le_m' _ _

/-- A cast keeps the sign of a non-NaN value. -/
theorem signBit_cast (ty' : FScalarTy) {x : FScalar ty} (h : x.isNaN = false) :
    signBit (cast ty' x) = signBit x := by
  obtain ⟨b, rfl, hb⟩ := eq_nan_or_bits x h
  have hc : (IEEEFloat.convert (e' := ty'.e) (m' := ty'.m) .rne b).isNaN = false := by
    rw [isNaN_convert ty'.one_le_e ty'.one_le_m']; exact hb
  simp only [cast, toCore_bits, ofCore_of_not_isNaN hc, signBit]
  exact sign_convert .rne hb

/-- A cast to the same type is the identity on non-NaN values. -/
theorem cast_self {x : FScalar ty} (h : x.isNaN = false) : cast ty x = x := by
  obtain ⟨b, rfl, hb⟩ := eq_nan_or_bits x h
  simp only [cast, toCore_bits, convert_self .rne hb]
  exact ofCore_of_not_isNaN hb

/-- An integer is never a NaN. -/
@[simp] theorem isNaN_ofInt (ty : FScalarTy) (z : Int) : (ofInt ty z).isNaN = false :=
  IEEEFloat.isNaN_ofInt ty.one_le_e ty.one_le_m' .rne z

theorem ofInt_zero (ty : FScalarTy) : ofInt ty 0 = zero ty := rfl

/-! ## Float → integer -/

theorem toInt_of_isNaN {c : IEEEFloat ty.e ty.m} (h : c.isNaN = true) : IEEEFloat.toInt .rtz c = .nan := by
  simp [IEEEFloat.toInt, (decode_eq_nan_iff c).mpr h]

/-- `NaN as I` is `0`. -/
theorem toIntSat_of_isNaN {x : FScalar ty} (h : x.isNaN = true) (lo hi : Int) : toIntSat lo hi x = 0 := by
  simp [toIntSat, toInt_of_isNaN (c := x.toCore) h]

/-- The saturating cast lies within the bounds of the integer type (`lo ≤ 0 ≤ hi`, as for every
Rust integer type). -/
theorem toIntSat_mem {lo hi : Int} (h0 : lo ≤ 0) (h1 : 0 ≤ hi) (x : FScalar ty) :
    lo ≤ toIntSat lo hi x ∧ toIntSat lo hi x ≤ hi := by
  unfold toIntSat
  split
  · omega
  · split <;> omega
  · omega

/-- The saturating cast agrees with `to_int_unchecked` wherever that is defined. -/
theorem toIntSat_of_toIntUnchecked {lo hi z : Int} {x : FScalar ty}
    (h : toIntUnchecked lo hi x = .ok z) : toIntSat lo hi x = z := by
  unfold toIntUnchecked at h; unfold toIntSat
  split at h
  · next z' hz =>
    rw [hz]; split at h
    · next hr => cases h; simp only; omega
    · cases h
  · cases h

/-- `to_int_unchecked` is defined exactly on finite values whose truncation is in range. -/
theorem toIntUnchecked_ne_undef_iff {lo hi : Int} {x : FScalar ty} :
    toIntUnchecked lo hi x ≠ .undef ↔
      ∃ z, IEEEFloat.toInt .rtz x.toCore = .int z ∧ lo ≤ z ∧ z ≤ hi := by
  unfold toIntUnchecked
  split
  · next z hz =>
    simp only [hz, IntResult.int.injEq, exists_eq_left']
    split <;> simp_all
  · next h =>
    simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
    intro z hz; exact absurd hz (h z)

theorem toIntUnchecked_eq_ok {lo hi : Int} {x : FScalar ty} (h : toIntUnchecked lo hi x ≠ .undef) :
    toIntUnchecked lo hi x = .ok (toIntSat lo hi x) := by
  obtain ⟨z, hz, h1, h2⟩ := toIntUnchecked_ne_undef_iff.mp h
  have : toIntUnchecked lo hi x = .ok z := by simp [toIntUnchecked, hz, h1, h2]
  rw [this, toIntSat_of_toIntUnchecked this]

end FScalar

end Aeneas.Std
