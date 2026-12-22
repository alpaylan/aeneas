module
public import Aeneas.Std.Float.Spec.Fields
public import Aeneas.Std.Float.Spec.Zeros
public import Aeneas.Std.Float.Spec.Encode
public import Aeneas.Std.Float.IEEE.Convert
public import Aeneas.Std.Float.IEEE.Compare
@[expose] public section

/-!
# Decode-level algebra of the IEEE core (lemma library A, DESIGN.md §9 M4)

Facts about bit patterns that hold in every format `(e, m)`, stated with the fields `sign`,
`biasedExp` and `frac` and proved from the definitions (no reals):

- **Fields.** A pattern is its three fields (`ofFields_fields`, `ext_fields`); `ofFields` reads
  back any fields modulo their widths (`sign_ofFields`, …).
- **Sign operations.** `neg`, `abs` and `copySign` change the sign field only (`neg_sign`, …), so
  they are involutive or idempotent where expected, and every classification is invariant under
  them (`isNaN_neg`, …).
- **The order key.** `compare` is the comparison of an integer key on non-NaN patterns: the
  magnitude field `bexp · 2^m + frac`, negated for a negative sign (`orderKey_eq`). Both zeros
  have key `0`, and the key determines the pattern up to the sign of zero
  (`orderKey_eq_orderKey_iff`). `neg` negates the key, `abs` takes its absolute value.
- **`compare` without trichotomy.** `compare x y = none` exactly when one operand is a NaN
  (`compare_eq_none_iff`); otherwise it is `Ord.compare` of the keys (`compare_of_not_nan`).
  Swapping the operands swaps the result (`compare_swap`).
- **Rounding.** `round` produces a NaN only from `Ext.nan` (`isNaN_round`), keeps the sign of
  every other value (`sign_round`), and is the identity on the decoding of every non-NaN pattern
  (`round_decode`). Hence a conversion to the same format is the identity on non-NaN patterns
  (`convert_self`), and a conversion keeps NaN-ness and the sign (`isNaN_convert`,
  `sign_convert`).

The formats are those of `WellFormed` (`2 ≤ e`, `1 ≤ m`); most facts need only `1 ≤ e` or
`1 ≤ m`, and say so.
-/

namespace Aeneas.Std.IEEE

namespace IEEEFloat

variable {e m : Nat}

/-! ## Fields -/

theorem toNat_lt (x : IEEEFloat e m) : x.toNat < 2 ^ (1 + e + m) := x.bits.isLt

theorem ext_toNat {x y : IEEEFloat e m} (h : x.toNat = y.toNat) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact BitVec.eq_of_toNat_eq h

theorem biasedExp_lt (x : IEEEFloat e m) : x.biasedExp < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos e)

theorem frac_lt (x : IEEEFloat e m) : x.frac < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)

/-- The magnitude field (exponent and fraction), the pattern without its sign bit. -/
theorem toNat_mod (x : IEEEFloat e m) : x.toNat % 2 ^ (e + m) = x.biasedExp * 2 ^ m + x.frac := by
  unfold biasedExp frac
  rw [Nat.pow_add, Nat.mul_comm (2 ^ e), Nat.mod_mul, Nat.shiftRight_eq_div_pow]
  ring

/-- A pattern is its sign bit and its magnitude field. -/
theorem toNat_eq (x : IEEEFloat e m) :
    x.toNat = (if x.sign then 2 ^ (e + m) else 0) + (x.biasedExp * 2 ^ m + x.frac) := by
  rw [← toNat_mod]
  have hlt := x.toNat_lt
  have h2 : 2 ^ (1 + e + m) = 2 * 2 ^ (e + m) := by
    rw [show 1 + e + m = (e + m) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hq : x.toNat / 2 ^ (e + m) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; omega
  have hd := Nat.div_add_mod x.toNat (2 ^ (e + m))
  unfold sign
  rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hq]
  generalize 2 ^ (e + m) = N at *
  have h01 : x.toNat / N = 0 ∨ x.toNat / N = 1 := by
    generalize x.toNat / N = q at hq; omega
  rcases h01 with h | h
  · rw [h] at hd ⊢; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [h] at hd ⊢; simp only [BEq.rfl, ↓reduceIte]; omega

/-- `ofFields` keeps its fields modulo their widths. -/
theorem ofFields_mod (s : Bool) (b f : Nat) :
    ofFields (e := e) (m := m) s (b % 2 ^ e) (f % 2 ^ m) = ofFields s b f := by
  simp only [ofFields, Nat.mod_mod]

@[simp] theorem sign_ofFields (s : Bool) (b f : Nat) : (ofFields (e := e) (m := m) s b f).sign = s := by
  rw [← ofFields_mod]; exact ofFields_sign s (Nat.mod_lt _ (Nat.two_pow_pos e)) (Nat.mod_lt _ (Nat.two_pow_pos m))

@[simp] theorem biasedExp_ofFields (s : Bool) (b f : Nat) :
    (ofFields (e := e) (m := m) s b f).biasedExp = b % 2 ^ e := by
  rw [← ofFields_mod]; exact ofFields_biasedExp s (Nat.mod_lt _ (Nat.two_pow_pos e)) (Nat.mod_lt _ (Nat.two_pow_pos m))

@[simp] theorem frac_ofFields (s : Bool) (b f : Nat) :
    (ofFields (e := e) (m := m) s b f).frac = f % 2 ^ m := by
  rw [← ofFields_mod]; exact ofFields_frac s (Nat.mod_lt _ (Nat.two_pow_pos e)) (Nat.mod_lt _ (Nat.two_pow_pos m))

/-- A pattern is its three fields. -/
@[simp] theorem ofFields_fields (x : IEEEFloat e m) : ofFields x.sign x.biasedExp x.frac = x := by
  apply ext_toNat
  rw [ofFields_toNat _ x.biasedExp_lt x.frac_lt, toNat_eq x]; ring

/-- Two patterns are equal iff their fields are. -/
theorem ext_fields {x y : IEEEFloat e m} (hs : x.sign = y.sign) (hb : x.biasedExp = y.biasedExp)
    (hf : x.frac = y.frac) : x = y := by
  rw [← ofFields_fields x, ← ofFields_fields y, hs, hb, hf]

theorem eq_iff_fields {x y : IEEEFloat e m} :
    x = y ↔ x.sign = y.sign ∧ x.biasedExp = y.biasedExp ∧ x.frac = y.frac :=
  ⟨fun h => h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨hs, hb, hf⟩ => ext_fields hs hb hf⟩

/-! ## The sign operations change the sign field only -/

@[simp] theorem neg_sign (x : IEEEFloat e m) : x.neg.sign = !x.sign := by simp [neg]
@[simp] theorem neg_biasedExp (x : IEEEFloat e m) : x.neg.biasedExp = x.biasedExp := by
  simp [neg, Nat.mod_eq_of_lt x.biasedExp_lt]
@[simp] theorem neg_frac (x : IEEEFloat e m) : x.neg.frac = x.frac := by
  simp [neg, Nat.mod_eq_of_lt x.frac_lt]

@[simp] theorem abs_sign (x : IEEEFloat e m) : x.abs.sign = false := by simp [abs]
@[simp] theorem abs_biasedExp (x : IEEEFloat e m) : x.abs.biasedExp = x.biasedExp := by
  simp [abs, Nat.mod_eq_of_lt x.biasedExp_lt]
@[simp] theorem abs_frac (x : IEEEFloat e m) : x.abs.frac = x.frac := by
  simp [abs, Nat.mod_eq_of_lt x.frac_lt]

@[simp] theorem copySign_sign (x y : IEEEFloat e m) : (x.copySign y).sign = y.sign := by simp [copySign]
@[simp] theorem copySign_biasedExp (x y : IEEEFloat e m) : (x.copySign y).biasedExp = x.biasedExp := by
  simp [copySign, Nat.mod_eq_of_lt x.biasedExp_lt]
@[simp] theorem copySign_frac (x y : IEEEFloat e m) : (x.copySign y).frac = x.frac := by
  simp [copySign, Nat.mod_eq_of_lt x.frac_lt]

@[simp] theorem neg_neg (x : IEEEFloat e m) : x.neg.neg = x := ext_fields (by simp) (by simp) (by simp)
@[simp] theorem abs_abs (x : IEEEFloat e m) : x.abs.abs = x.abs := ext_fields (by simp) (by simp) (by simp)
@[simp] theorem abs_neg (x : IEEEFloat e m) : x.neg.abs = x.abs := ext_fields (by simp) (by simp) (by simp)
@[simp] theorem abs_copySign (x y : IEEEFloat e m) : (x.copySign y).abs = x.abs :=
  ext_fields (by simp) (by simp) (by simp)
@[simp] theorem copySign_copySign (x y z : IEEEFloat e m) : (x.copySign y).copySign z = x.copySign z :=
  ext_fields (by simp) (by simp) (by simp)

theorem abs_of_sign_false {x : IEEEFloat e m} (h : x.sign = false) : x.abs = x :=
  ext_fields (by simp [h]) (by simp) (by simp)

theorem abs_of_sign_true {x : IEEEFloat e m} (h : x.sign = true) : x.abs = x.neg :=
  ext_fields (by simp [h]) (by simp) (by simp)

theorem copySign_eq_abs {x y : IEEEFloat e m} (h : y.sign = false) : x.copySign y = x.abs :=
  ext_fields (by simp [h]) (by simp) (by simp)

theorem copySign_eq_neg_abs {x y : IEEEFloat e m} (h : y.sign = true) : x.copySign y = x.abs.neg :=
  ext_fields (by simp [h]) (by simp) (by simp)

/-- `x.copySign x = x`. -/
@[simp] theorem copySign_self (x : IEEEFloat e m) : x.copySign x = x := ext_fields (by simp) (by simp) (by simp)

/-! Every classification reads only the exponent and fraction fields, so it is invariant under
the sign operations. -/

section Classification

variable (x y : IEEEFloat e m)

@[simp] theorem isNaN_neg : x.neg.isNaN = x.isNaN := by simp [isNaN]
@[simp] theorem isNaN_abs : x.abs.isNaN = x.isNaN := by simp [isNaN]
@[simp] theorem isNaN_copySign : (x.copySign y).isNaN = x.isNaN := by simp [isNaN]
@[simp] theorem isInf_neg : x.neg.isInf = x.isInf := by simp [isInf]
@[simp] theorem isInf_abs : x.abs.isInf = x.isInf := by simp [isInf]
@[simp] theorem isInf_copySign : (x.copySign y).isInf = x.isInf := by simp [isInf]
@[simp] theorem isFinite_neg : x.neg.isFinite = x.isFinite := by simp [isFinite]
@[simp] theorem isFinite_abs : x.abs.isFinite = x.isFinite := by simp [isFinite]
@[simp] theorem isFinite_copySign : (x.copySign y).isFinite = x.isFinite := by simp [isFinite]
@[simp] theorem isZero_neg : x.neg.isZero = x.isZero := by simp [isZero]
@[simp] theorem isZero_abs : x.abs.isZero = x.isZero := by simp [isZero]
@[simp] theorem isZero_copySign : (x.copySign y).isZero = x.isZero := by simp [isZero]
@[simp] theorem isSubnormal_neg : x.neg.isSubnormal = x.isSubnormal := by simp [isSubnormal]
@[simp] theorem isSubnormal_abs : x.abs.isSubnormal = x.isSubnormal := by simp [isSubnormal]
@[simp] theorem isSubnormal_copySign : (x.copySign y).isSubnormal = x.isSubnormal := by simp [isSubnormal]
@[simp] theorem isNormal_neg : x.neg.isNormal = x.isNormal := by simp [isNormal]
@[simp] theorem isNormal_abs : x.abs.isNormal = x.isNormal := by simp [isNormal]
@[simp] theorem isNormal_copySign : (x.copySign y).isNormal = x.isNormal := by simp [isNormal]

end Classification

/-! ## Special patterns -/

theorem expSpecial_pos (he : 1 ≤ e) : 0 < expSpecial e := by
  unfold expSpecial; have : 2 ≤ 2 ^ e := Nat.le_self_pow (by omega) 2; omega

@[simp] theorem zero_sign (s : Bool) : (zero (e := e) (m := m) s).sign = s := sign_ofFields ..
@[simp] theorem inf_sign (s : Bool) : (inf (e := e) (m := m) s).sign = s := sign_ofFields ..
@[simp] theorem maxFinite_sign (s : Bool) : (maxFinite (e := e) (m := m) s).sign = s := sign_ofFields ..

theorem zero_isNaN (s : Bool) : (zero (e := e) (m := m) s).isNaN = false := by simp [isNaN, zero]

theorem zero_isZero (s : Bool) : (zero (e := e) (m := m) s).isZero = true := by simp [isZero, zero]

theorem inf_isNaN (s : Bool) : (inf (e := e) (m := m) s).isNaN = false := by simp [isNaN, inf]

theorem maxFinite_isNaN (he : 1 ≤ e) (s : Bool) : (maxFinite (e := e) (m := m) s).isNaN = false := by
  have h1 := expSpecial_pos he
  have h2 := expSpecial_lt e
  simp only [isNaN, maxFinite, biasedExp_ofFields, Nat.mod_eq_of_lt (by omega : expSpecial e - 1 < 2 ^ e)]
  simp only [beq_iff_eq, Bool.and_eq_false_imp]; omega

/-- The canonical NaN is a NaN in every format with a fraction field. -/
theorem qnan_isNaN (hm : 1 ≤ m) : (qnan : IEEEFloat e m).isNaN = true := by
  have hlt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  simp only [isNaN, qnan, biasedExp_ofFields, frac_ofFields, Nat.mod_eq_of_lt (expSpecial_lt e),
    Nat.mod_eq_of_lt hlt, BEq.rfl, Bool.true_and, bne_iff_ne, ne_eq]
  exact (Nat.two_pow_pos _).ne'

theorem zero_neg (s : Bool) : (zero (e := e) (m := m) s).neg = zero !s :=
  ext_fields (by simp) (by simp [zero]) (by simp [zero])

/-! ## The order key -/

/-- The magnitude field, `bexp · 2^m + frac`. -/
def mag (x : IEEEFloat e m) : Nat := x.biasedExp * 2 ^ m + x.frac

theorem orderKey_eq (x : IEEEFloat e m) :
    x.orderKey = if x.sign then -(x.mag : Int) else x.mag := by
  unfold orderKey mag; rw [toNat_mod]

theorem mag_eq_zero_iff (x : IEEEFloat e m) : x.mag = 0 ↔ x.isZero = true := by
  unfold mag isZero
  have := Nat.two_pow_pos m
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h; have : x.biasedExp * 2 ^ m = 0 := by omega
    exact ⟨by simpa [(Nat.two_pow_pos m).ne'] using this, by omega⟩
  · rintro ⟨h1, h2⟩; simp [h1, h2]

/-- The magnitude determines the exponent and fraction fields. -/
theorem mag_inj {x y : IEEEFloat e m} (h : x.mag = y.mag) :
    x.biasedExp = y.biasedExp ∧ x.frac = y.frac := by
  unfold mag at h
  have hx := x.frac_lt; have hy := y.frac_lt
  have h1 : (x.biasedExp * 2 ^ m + x.frac) % 2 ^ m = (y.biasedExp * 2 ^ m + y.frac) % 2 ^ m := by rw [h]
  have h2 : (x.biasedExp * 2 ^ m + x.frac) / 2 ^ m = (y.biasedExp * 2 ^ m + y.frac) / 2 ^ m := by rw [h]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mul_comm y.biasedExp,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hy] at h1
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt hx, Nat.mul_comm y.biasedExp,
    Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt hy] at h2
  exact ⟨by simpa using h2, h1⟩

@[simp] theorem neg_mag (x : IEEEFloat e m) : x.neg.mag = x.mag := by simp [mag]
@[simp] theorem abs_mag (x : IEEEFloat e m) : x.abs.mag = x.mag := by simp [mag]

/-- The key determines a pattern up to the sign of a zero. -/
theorem orderKey_eq_orderKey_iff {x y : IEEEFloat e m} :
    x.orderKey = y.orderKey ↔ x = y ∨ (x.isZero = true ∧ y.isZero = true) := by
  constructor
  · intro h
    rw [orderKey_eq, orderKey_eq] at h
    by_cases hs : x.sign = y.sign
    · have hm : x.mag = y.mag := by
        rw [hs] at h; split at h <;> omega
      obtain ⟨hb, hf⟩ := mag_inj hm
      exact .inl (ext_fields hs hb hf)
    · have : x.mag = 0 ∧ y.mag = 0 := by
        cases hx : x.sign <;> cases hy : y.sign <;> simp_all
      exact .inr ⟨(mag_eq_zero_iff x).mp this.1, (mag_eq_zero_iff y).mp this.2⟩
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [orderKey_eq, orderKey_eq, (mag_eq_zero_iff x).mpr hx, (mag_eq_zero_iff y).mpr hy]
      simp

theorem orderKey_neg (x : IEEEFloat e m) : x.neg.orderKey = -x.orderKey := by
  rw [orderKey_eq, orderKey_eq, neg_sign, neg_mag]
  rcases Bool.eq_false_or_eq_true x.sign with hs | hs <;> simp [hs]

theorem orderKey_abs (x : IEEEFloat e m) : x.abs.orderKey = |x.orderKey| := by
  rw [orderKey_eq, orderKey_eq, abs_sign, abs_mag]
  rcases Bool.eq_false_or_eq_true x.sign with hs | hs <;> simp [hs]

theorem orderKey_nonneg_iff {x : IEEEFloat e m} :
    0 ≤ x.orderKey ↔ x.sign = false ∨ x.isZero = true := by
  rw [orderKey_eq, ← mag_eq_zero_iff]
  rcases Bool.eq_false_or_eq_true x.sign with hs | hs <;> rw [hs] <;> simp

theorem orderKey_pos_iff {x : IEEEFloat e m} :
    0 < x.orderKey ↔ x.sign = false ∧ x.isZero = false := by
  rw [orderKey_eq]
  have := mag_eq_zero_iff x
  cases x.sign <;> cases hz : x.isZero <;> simp_all; omega

theorem orderKey_zero (s : Bool) : (zero (e := e) (m := m) s).orderKey = 0 :=
  (orderKey_eq_orderKey_iff.mpr (.inr ⟨zero_isZero s, zero_isZero false⟩)).trans
    (by rw [orderKey_eq]; simp [mag, zero])

/-! ## `compare` -/

theorem compare_eq_none_iff {x y : IEEEFloat e m} :
    compare x y = none ↔ x.isNaN = true ∨ y.isNaN = true := by
  unfold compare; split <;> simp_all

theorem compare_of_not_nan {x y : IEEEFloat e m} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    compare x y = some (Ord.compare x.orderKey y.orderKey) := by
  simp [compare, hx, hy]

theorem compare_of_nan_left {x : IEEEFloat e m} (hx : x.isNaN = true) (y : IEEEFloat e m) :
    compare x y = none := compare_eq_none_iff.mpr (.inl hx)

theorem compare_of_nan_right (x : IEEEFloat e m) {y : IEEEFloat e m} (hy : y.isNaN = true) :
    compare x y = none := compare_eq_none_iff.mpr (.inr hy)

theorem compare_swap (x y : IEEEFloat e m) : compare y x = (compare x y).map Ordering.swap := by
  unfold compare
  rw [Bool.or_comm]
  split
  · rfl
  · simp only [Option.map_some]; rw [Int.compare_swap]

theorem compare_self {x : IEEEFloat e m} (hx : x.isNaN = false) : compare x x = some .eq := by
  rw [compare_of_not_nan hx hx]; simp

theorem compare_neg_neg (x y : IEEEFloat e m) : compare x.neg y.neg = compare y x := by
  unfold compare
  simp only [isNaN_neg, orderKey_neg, Bool.or_comm]
  split
  · rfl
  · simp only [Option.some.injEq]
    rcases lt_trichotomy x.orderKey y.orderKey with h | h | h
    · rw [compare_gt_iff_gt.mpr (by omega), compare_gt_iff_gt.mpr h]
    · rw [h]; simp
    · rw [compare_lt_iff_lt.mpr (by omega), compare_lt_iff_lt.mpr h]

/-! ## Rounding -/

theorem isNaN_overflow (he : 1 ≤ e) (mode : Mode) (s : Bool) :
    (overflow (e := e) (m := m) mode s).isNaN = false := by
  unfold overflow; cases mode <;> cases s <;> simp [inf_isNaN, maxFinite_isNaN he]

theorem sign_overflow (mode : Mode) (s : Bool) : (overflow (e := e) (m := m) mode s).sign = s := by
  unfold overflow; cases mode <;> cases s <;> simp

theorem isNaN_encodeBody (he : 1 ≤ e) (mode : Mode) (s : Bool) (n : Nat) (q : Int) :
    (encodeBody (e := e) (m := m) mode s n q).isNaN = false := by
  have h1 := expSpecial_pos he
  have h2 := expSpecial_lt e
  unfold encodeBody
  split
  · simp only [isNaN, biasedExp_ofFields, Nat.zero_mod, beq_iff_eq, Bool.and_eq_false_imp]; omega
  · dsimp only
    split
    · exact isNaN_overflow he mode s
    · simp only [isNaN, biasedExp_ofFields, beq_iff_eq, Bool.and_eq_false_imp]
      rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem sign_encodeBody (mode : Mode) (s : Bool) (n : Nat) (q : Int) :
    (encodeBody (e := e) (m := m) mode s n q).sign = s := by
  unfold encodeBody
  split
  · simp
  · dsimp only; split
    · exact sign_overflow mode s
    · simp

/-- `encode` never produces a NaN: its exponent field is below the special one, or it overflows
to an infinity or the largest finite value. -/
theorem isNaN_encode (he : 1 ≤ e) (mode : Mode) (s : Bool) (n : Nat) (q : Int) :
    (encode (e := e) (m := m) mode s n q).isNaN = false := by
  rw [encode_eq]; split <;> exact isNaN_encodeBody he ..

theorem sign_encode (mode : Mode) (s : Bool) (n : Nat) (q : Int) :
    (encode (e := e) (m := m) mode s n q).sign = s := by
  rw [encode_eq]; split <;> exact sign_encodeBody ..

/-- `round` produces a NaN exactly from `Ext.nan`. -/
theorem isNaN_round (he : 1 ≤ e) (hm : 1 ≤ m) (mode : Mode) (r : Ext) :
    (round (e := e) (m := m) mode r).isNaN = (r == .nan) := by
  cases r with
  | nan => simp [round, qnan_isNaN hm]
  | inf s => simp [round, inf_isNaN]
  | zero s => simp [round, zero_isNaN]
  | num x => simp [round, roundLocated, isNaN_encode he]

/-- `round` keeps the sign of every value but NaN. -/
theorem sign_round (mode : Mode) {r : Ext} (hr : r ≠ .nan) :
    (round (e := e) (m := m) mode r).sign = r.signOf := by
  cases r with
  | nan => exact absurd rfl hr
  | inf s => simp [round, Ext.signOf]
  | zero s => simp [round, Ext.signOf]
  | num x => simp [round, roundLocated, sign_encode, Ext.signOf]

theorem roundsUp_exact (mode : Mode) (s : Bool) (n : Nat) : roundsUp mode s n .exact = false := by
  cases mode <;> rfl

/-- Rounding an exact value at its own exponent keeps its mantissa. -/
theorem roundAt_exact_self (mode : Mode) {x : Located} (hx : x.loc = .exact) :
    roundAt mode x.ex x = x.mant := by
  simp [roundAt, shiftLoc, hx, roundsUp_exact]

/-- `round` of an exact value whose exponent is the format's quantum for it is `encode`, with
nothing to round. -/
theorem roundLocated_exact (mode : Mode) {x : Located} (hx : x.loc = .exact)
    (hq : quantum (e := e) (m := m) ((log2 x.mant : Int) + x.ex) = x.ex) :
    roundLocated (e := e) (m := m) mode x = encode mode x.sign x.mant x.ex := by
  simp only [roundLocated, hq, roundAt_exact_self mode hx]

theorem decode_eq_nan_iff (x : IEEEFloat e m) : x.decode = .nan ↔ x.isNaN = true := by
  dsimp only [decode, isNaN]
  split
  · split <;> simp_all
  · split <;> (try split) <;> simp_all

theorem signOf_decode (x : IEEEFloat e m) (hx : x.isNaN = false) : x.decode.signOf = x.sign := by
  dsimp only [decode]
  split
  · split
    · rfl
    · next h1 h2 => simp [isNaN, h1, h2] at hx
  · split <;> (try split) <;> rfl

/-- **`round` inverts `decode`** on every pattern but a NaN: decoding is exact, and an exact
value of the format rounds to itself in every mode. -/
theorem round_decode (mode : Mode) {x : IEEEFloat e m} (hx : x.isNaN = false) :
    round mode x.decode = x := by
  have hf := x.frac_lt
  have hb := x.biasedExp_lt
  have hpow : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  dsimp only [decode]
  split
  · next hs =>
    split
    · next h0 =>
      exact ext_fields (by simp [round]) (by simp [round, inf, hs, Nat.mod_eq_of_lt (expSpecial_lt e)])
        (by simp [round, inf, h0])
    · next h0 => simp [isNaN, hs, h0] at hx
  · next hs =>
    split
    · next hb0 =>
      split
      · next h0 => exact ext_fields (by simp [round]) (by simp [round, zero, hb0]) (by simp [round, zero, h0])
      · next h0 =>
        -- a subnormal, `frac · 2^qmin`: on the subnormal grid already
        have hl : log2 x.frac < m := by rw [log2_eq]; exact (Nat.log2_lt h0).mpr hf
        have hq : quantum (e := e) (m := m) ((log2 x.frac : Int) + qmin e m) = qmin e m := by
          unfold quantum; omega
        have hne : x.frac ≠ 2 ^ (m + 1) := Nat.ne_of_lt (Nat.lt_trans hf hpow)
        show roundLocated mode _ = x
        rw [roundLocated_exact (x := ⟨x.sign, x.frac, qmin e m, .exact⟩) mode rfl hq, encode_eq,
          ite_eq_right hne]
        unfold encodeBody
        rw [ite_eq_left hf]
        exact ext_fields (by simp) (by simp [hb0]) (by simp [Nat.mod_eq_of_lt hf])
    · next hb0 =>
      -- a normal value, `(2^m + frac) · 2^(qmin + bexp - 1)`
      have hlo : 2 ^ m ≤ 2 ^ m + x.frac := Nat.le_add_right _ _
      have hhi : 2 ^ m + x.frac < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      have hl : log2 (2 ^ m + x.frac) = m := by rw [log2_eq]; exact log2_eq_of_bounds hlo hhi
      have hb1 : 1 ≤ x.biasedExp := Nat.pos_of_ne_zero hb0
      have hq : quantum (e := e) (m := m) ((log2 (2 ^ m + x.frac) : Int) + (qmin e m + x.biasedExp - 1)) =
          qmin e m + x.biasedExp - 1 := by
        rw [hl]; unfold quantum; omega
      have hlt : x.biasedExp < expSpecial e :=
        Nat.lt_of_le_of_ne (by unfold expSpecial; omega) hs
      have hbe : (qmin e m + ↑x.biasedExp - 1 - qmin e m + 1).toNat = x.biasedExp := by omega
      show roundLocated mode _ = x
      rw [roundLocated_exact (x := ⟨x.sign, 2 ^ m + x.frac, qmin e m + x.biasedExp - 1, .exact⟩) mode rfl hq,
        encode_eq, ite_eq_right (Nat.ne_of_lt hhi)]
      unfold encodeBody
      rw [ite_eq_right (Nat.not_lt.mpr hlo)]
      dsimp only
      rw [hbe, ite_eq_right (Nat.not_le.mpr hlt), Nat.add_sub_cancel_left]
      exact ofFields_fields x

/-- Converting to the same format is the identity on non-NaN patterns. -/
theorem convert_self (mode : Mode) {x : IEEEFloat e m} (hx : x.isNaN = false) :
    (convert mode x : IEEEFloat e m) = x := round_decode mode hx

/-- A conversion gives a NaN exactly from a NaN. -/
theorem isNaN_convert {e' m' : Nat} (he : 1 ≤ e') (hm : 1 ≤ m') (mode : Mode) (x : IEEEFloat e m) :
    (convert mode x : IEEEFloat e' m').isNaN = x.isNaN := by
  unfold convert
  rw [isNaN_round he hm]
  cases h : x.isNaN
  · have : x.decode ≠ .nan := fun h' => by simp [(decode_eq_nan_iff x).mp h'] at h
    simpa using this
  · simp [(decode_eq_nan_iff x).mpr h]

/-- A conversion keeps the sign of a non-NaN pattern. -/
theorem sign_convert {e' m' : Nat} (mode : Mode) {x : IEEEFloat e m} (hx : x.isNaN = false) :
    (convert mode x : IEEEFloat e' m').sign = x.sign := by
  unfold convert
  rw [sign_round mode (fun h => by simp [(decode_eq_nan_iff x).mp h] at hx), signOf_decode x hx]

/-- An integer never rounds to a NaN. -/
theorem isNaN_ofInt (he : 1 ≤ e) (hm : 1 ≤ m) (mode : Mode) (z : Int) :
    (ofInt (e := e) (m := m) mode z).isNaN = false := by
  unfold ofInt; rw [isNaN_round he hm]; unfold Ext.ofInt; split <;> simp

end IEEEFloat

end Aeneas.Std.IEEE
