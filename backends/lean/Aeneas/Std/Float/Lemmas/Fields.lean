module
public import Aeneas.Std.Float.IEEE.Bits
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# The field view of a bit pattern (lemma library A, DESIGN.md §9 M4)

A pattern `x : IEEEFloat e m` *is* its three fields: `x = ofFields x.sign x.biasedExp x.frac`
(`ofFields_self`), and two patterns with the same fields are equal (`ext_fields`). Every
classification predicate (`isNaN`, `isInf`, `isFinite`, `isZero`, `isSubnormal`, `isNormal`,
`isQuiet`, `isSignaling`) reads only the exponent and fraction fields, and the bitwise sign
operations `neg`, `abs`, `copySign` change only the sign field. Together these give the sign
algebra and the classification facts of the sign operations without unfolding any arithmetic.

`ofFields_*` were in `Spec/Fields.lean`; they do not need the reals, so they live here and the
Mathlib-free part of the library can use them.
-/

namespace Aeneas.Std.IEEE

namespace IEEEFloat

variable {e m : Nat}

/-! ## Building a pattern from fields -/

private theorem fields_lt {b f : Nat} (hb : b < 2 ^ e) (hf : f < 2 ^ m) :
    b * 2 ^ m + f < 2 ^ (e + m) :=
  calc b * 2 ^ m + f < (b + 1) * 2 ^ m := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ 2 ^ e * 2 ^ m := Nat.mul_le_mul_right _ hb
    _ = 2 ^ (e + m) := (Nat.pow_add _ _ _).symm

/-- The bit pattern of `ofFields`, when the fields fit. -/
theorem ofFields_toNat (s : Bool) {b f : Nat} (hb : b < 2 ^ e) (hf : f < 2 ^ m) :
    (ofFields (e := e) (m := m) s b f).toNat = (if s then 2 ^ (e + m) else 0) + b * 2 ^ m + f := by
  unfold ofFields ofBits toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hf]
  apply Nat.mod_eq_of_lt
  have hl := fields_lt hb hf
  have h2 : 2 ^ (1 + e + m) = 2 * 2 ^ (e + m) := by
    rw [show 1 + e + m = (e + m) + 1 by omega, Nat.pow_succ]; ring
  rw [h2]; cases s <;> simp only [Bool.false_eq_true, reduceIte] <;> omega

private theorem ofFields_toNat' (s : Bool) {b f : Nat} (hb : b < 2 ^ e) (hf : f < 2 ^ m) :
    (ofFields (e := e) (m := m) s b f).toNat = f + ((if s then 2 ^ e else 0) + b) * 2 ^ m := by
  rw [ofFields_toNat s hb hf]; cases s <;> simp only [Bool.false_eq_true, reduceIte, Nat.pow_add] <;> ring

theorem ofFields_frac (s : Bool) {b f : Nat} (hb : b < 2 ^ e) (hf : f < 2 ^ m) :
    (ofFields (e := e) (m := m) s b f).frac = f := by
  unfold frac; rw [ofFields_toNat' s hb hf, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf]

theorem ofFields_biasedExp (s : Bool) {b f : Nat} (hb : b < 2 ^ e) (hf : f < 2 ^ m) :
    (ofFields (e := e) (m := m) s b f).biasedExp = b := by
  unfold biasedExp
  rw [ofFields_toNat' s hb hf, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hf, Nat.zero_add]
  cases s <;> simp [Nat.mod_eq_of_lt hb]

theorem ofFields_sign (s : Bool) {b f : Nat} (hb : b < 2 ^ e) (hf : f < 2 ^ m) :
    (ofFields (e := e) (m := m) s b f).sign = s := by
  unfold sign
  have hl := fields_lt hb hf
  rw [ofFields_toNat s hb hf, Nat.shiftRight_eq_div_pow, Nat.add_assoc]
  cases s
  · simp [Nat.div_eq_of_lt hl]
  · simp only [reduceIte]
    rw [show 2 ^ (e + m) + (b * 2 ^ m + f) = (b * 2 ^ m + f) + 1 * 2 ^ (e + m) by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl]; rfl

theorem expSpecial_lt (e : Nat) : expSpecial e < 2 ^ e := by
  unfold expSpecial; have := Nat.two_pow_pos e; omega

/-! ## Every pattern is its fields -/

theorem toNat_lt (x : IEEEFloat e m) : x.toNat < 2 ^ (1 + e + m) := x.bits.isLt

theorem frac_lt (x : IEEEFloat e m) : x.frac < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)

theorem biasedExp_lt (x : IEEEFloat e m) : x.biasedExp < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos e)

theorem toNat_inj {x y : IEEEFloat e m} : x.toNat = y.toNat ↔ x = y := by
  constructor
  · intro h; cases x; cases y; simp only [toNat] at h; congr; exact BitVec.eq_of_toNat_eq h
  · rintro rfl; rfl

/-- The pattern, from its fields. -/
theorem toNat_eq_fields (x : IEEEFloat e m) :
    x.toNat = (if x.sign then 2 ^ (e + m) else 0) + x.biasedExp * 2 ^ m + x.frac := by
  have hx := toNat_lt x
  have h2 : 2 ^ (1 + e + m) = 2 * 2 ^ (e + m) := by
    rw [show 1 + e + m = (e + m) + 1 by omega, Nat.pow_succ]; ring
  -- low part: the exponent and fraction fields
  have hlow : x.toNat % 2 ^ (e + m) = x.biasedExp * 2 ^ m + x.frac := by
    unfold biasedExp frac
    rw [Nat.shiftRight_eq_div_pow, Nat.add_comm e m, Nat.pow_add, Nat.mod_mul]
    ring
  have hhigh : x.toNat / 2 ^ (e + m) = if x.sign then 1 else 0 := by
    unfold sign; rw [Nat.shiftRight_eq_div_pow]
    have : x.toNat / 2 ^ (e + m) < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← h2]; exact hx)
    generalize x.toNat / 2 ^ (e + m) = q at this ⊢
    rcases (by omega : q = 0 ∨ q = 1) with h | h <;> simp [h]
  have := Nat.div_add_mod x.toNat (2 ^ (e + m))
  rw [hlow, hhigh] at this
  cases hs : x.sign <;> simp only [hs, Bool.false_eq_true, reduceIte] at this ⊢ <;> omega

/-- **A pattern is its fields.** -/
theorem ofFields_self (x : IEEEFloat e m) : ofFields x.sign x.biasedExp x.frac = x := by
  rw [← toNat_inj, ofFields_toNat _ (biasedExp_lt x) (frac_lt x), toNat_eq_fields x]

/-- Two patterns with the same fields are equal. -/
theorem ext_fields {x y : IEEEFloat e m} (hs : x.sign = y.sign) (hb : x.biasedExp = y.biasedExp)
    (hf : x.frac = y.frac) : x = y := by
  rw [← ofFields_self x, ← ofFields_self y, hs, hb, hf]

/-- Patterns are equal exactly when their fields are. -/
theorem eq_iff_fields {x y : IEEEFloat e m} :
    x = y ↔ x.sign = y.sign ∧ x.biasedExp = y.biasedExp ∧ x.frac = y.frac :=
  ⟨by rintro rfl; exact ⟨rfl, rfl, rfl⟩, fun ⟨h1, h2, h3⟩ => ext_fields h1 h2 h3⟩

/-- `ofFields` with fields of a pattern: the three fields, read back. -/
theorem fields_ofFields (s : Bool) (x : IEEEFloat e m) :
    (ofFields (e := e) (m := m) s x.biasedExp x.frac).sign = s ∧
    (ofFields (e := e) (m := m) s x.biasedExp x.frac).biasedExp = x.biasedExp ∧
    (ofFields (e := e) (m := m) s x.biasedExp x.frac).frac = x.frac :=
  ⟨ofFields_sign s (biasedExp_lt x) (frac_lt x), ofFields_biasedExp s (biasedExp_lt x) (frac_lt x),
    ofFields_frac s (biasedExp_lt x) (frac_lt x)⟩

/-! ## The fields of the constants -/

private theorem zero_lt_two_pow (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

@[simp] theorem sign_zero (s : Bool) : (zero (e := e) (m := m) s).sign = s :=
  ofFields_sign s (zero_lt_two_pow e) (zero_lt_two_pow m)
@[simp] theorem biasedExp_zero (s : Bool) : (zero (e := e) (m := m) s).biasedExp = 0 :=
  ofFields_biasedExp s (zero_lt_two_pow e) (zero_lt_two_pow m)
@[simp] theorem frac_zero (s : Bool) : (zero (e := e) (m := m) s).frac = 0 :=
  ofFields_frac s (zero_lt_two_pow e) (zero_lt_two_pow m)
@[simp] theorem isZero_zero (s : Bool) : (zero (e := e) (m := m) s).isZero = true := by
  simp [isZero]
@[simp] theorem sign_inf (s : Bool) : (inf (e := e) (m := m) s).sign = s :=
  ofFields_sign s (expSpecial_lt e) (zero_lt_two_pow m)
@[simp] theorem biasedExp_inf (s : Bool) : (inf (e := e) (m := m) s).biasedExp = expSpecial e :=
  ofFields_biasedExp s (expSpecial_lt e) (zero_lt_two_pow m)
@[simp] theorem frac_inf (s : Bool) : (inf (e := e) (m := m) s).frac = 0 :=
  ofFields_frac s (expSpecial_lt e) (zero_lt_two_pow m)
@[simp] theorem isNaN_inf (s : Bool) : (inf (e := e) (m := m) s).isNaN = false := by simp [isNaN]
@[simp] theorem isInf_inf (s : Bool) : (inf (e := e) (m := m) s).isInf = true := by simp [isInf]

/-! ## The sign operations change only the sign field -/

@[simp] theorem sign_neg (x : IEEEFloat e m) : x.neg.sign = !x.sign := (fields_ofFields _ x).1
@[simp] theorem biasedExp_neg (x : IEEEFloat e m) : x.neg.biasedExp = x.biasedExp := (fields_ofFields _ x).2.1
@[simp] theorem frac_neg (x : IEEEFloat e m) : x.neg.frac = x.frac := (fields_ofFields _ x).2.2
@[simp] theorem sign_abs (x : IEEEFloat e m) : x.abs.sign = false := (fields_ofFields _ x).1
@[simp] theorem biasedExp_abs (x : IEEEFloat e m) : x.abs.biasedExp = x.biasedExp := (fields_ofFields _ x).2.1
@[simp] theorem frac_abs (x : IEEEFloat e m) : x.abs.frac = x.frac := (fields_ofFields _ x).2.2
@[simp] theorem sign_copySign (x y : IEEEFloat e m) : (x.copySign y).sign = y.sign := (fields_ofFields _ x).1
@[simp] theorem biasedExp_copySign (x y : IEEEFloat e m) : (x.copySign y).biasedExp = x.biasedExp :=
  (fields_ofFields _ x).2.1
@[simp] theorem frac_copySign (x y : IEEEFloat e m) : (x.copySign y).frac = x.frac := (fields_ofFields _ x).2.2

/-! ## The sign algebra -/

@[simp] theorem neg_neg (x : IEEEFloat e m) : x.neg.neg = x := ext_fields (by simp) (by simp) (by simp)
@[simp] theorem abs_abs (x : IEEEFloat e m) : x.abs.abs = x.abs := ext_fields (by simp) (by simp) (by simp)
@[simp] theorem abs_neg (x : IEEEFloat e m) : x.neg.abs = x.abs := ext_fields (by simp) (by simp) (by simp)
theorem neg_inj {x y : IEEEFloat e m} : x.neg = y.neg ↔ x = y :=
  ⟨fun h => by rw [← neg_neg x, h, neg_neg], fun h => h ▸ rfl⟩
@[simp] theorem copySign_self (x : IEEEFloat e m) : x.copySign x = x := ext_fields (by simp) (by simp) (by simp)
@[simp] theorem copySign_copySign (x y z : IEEEFloat e m) : (x.copySign y).copySign z = x.copySign z :=
  ext_fields (by simp) (by simp) (by simp)
@[simp] theorem abs_copySign (x y : IEEEFloat e m) : (x.copySign y).abs = x.abs := ext_fields (by simp) (by simp) (by simp)
@[simp] theorem copySign_abs (x y : IEEEFloat e m) : x.abs.copySign y = x.copySign y :=
  ext_fields (by simp) (by simp) (by simp)
@[simp] theorem copySign_neg (x y : IEEEFloat e m) : x.neg.copySign y = x.copySign y :=
  ext_fields (by simp) (by simp) (by simp)
@[simp] theorem neg_copySign (x y : IEEEFloat e m) : (x.copySign y).neg = x.copySign y.neg :=
  ext_fields (by simp) (by simp) (by simp)
/-- A pattern with a clear sign bit is its own absolute value. -/
theorem abs_of_sign {x : IEEEFloat e m} (h : x.sign = false) : x.abs = x := ext_fields (by simp [h]) (by simp) (by simp)
/-- A pattern with a set sign bit is the negation of its absolute value. -/
theorem neg_abs_of_sign {x : IEEEFloat e m} (h : x.sign = true) : x.abs.neg = x :=
  ext_fields (by simp [h]) (by simp) (by simp)
/-- `copySign` is `abs` or `-abs`, by the sign of the second operand. -/
theorem copySign_eq (x y : IEEEFloat e m) : x.copySign y = if y.sign then x.abs.neg else x.abs := by
  cases h : y.sign <;> exact ext_fields (by simp [h]) (by simp) (by simp)
@[simp] theorem neg_ne_self (x : IEEEFloat e m) : x.neg ≠ x := fun h => by
  have := congrArg sign h; simp at this

/-! ## Classification reads only the exponent and fraction fields -/

/-- Two patterns with the same exponent and fraction fields: they differ at most in sign. -/
structure SameMag (x y : IEEEFloat e m) : Prop where
  biasedExp : x.biasedExp = y.biasedExp
  frac : x.frac = y.frac

namespace SameMag
variable {x y : IEEEFloat e m} (h : SameMag x y)
include h
theorem isNaN : x.isNaN = y.isNaN := by simp [IEEEFloat.isNaN, h.biasedExp, h.frac]
theorem isInf : x.isInf = y.isInf := by simp [IEEEFloat.isInf, h.biasedExp, h.frac]
theorem isFinite : x.isFinite = y.isFinite := by simp [IEEEFloat.isFinite, h.biasedExp]
theorem isZero : x.isZero = y.isZero := by simp [IEEEFloat.isZero, h.biasedExp, h.frac]
theorem isSubnormal : x.isSubnormal = y.isSubnormal := by simp [IEEEFloat.isSubnormal, h.biasedExp, h.frac]
theorem isNormal : x.isNormal = y.isNormal := by simp [IEEEFloat.isNormal, h.biasedExp]
theorem isQuiet : x.isQuiet = y.isQuiet := by simp [IEEEFloat.isQuiet, h.isNaN, h.frac]
theorem isSignaling : x.isSignaling = y.isSignaling := by simp [IEEEFloat.isSignaling, h.isNaN, h.frac]
end SameMag

theorem sameMag_neg (x : IEEEFloat e m) : SameMag x.neg x := ⟨by simp, by simp⟩
theorem sameMag_abs (x : IEEEFloat e m) : SameMag x.abs x := ⟨by simp, by simp⟩
theorem sameMag_copySign (x y : IEEEFloat e m) : SameMag (x.copySign y) x := ⟨by simp, by simp⟩

@[simp] theorem isNaN_neg (x : IEEEFloat e m) : x.neg.isNaN = x.isNaN := (sameMag_neg x).isNaN
@[simp] theorem isInf_neg (x : IEEEFloat e m) : x.neg.isInf = x.isInf := (sameMag_neg x).isInf
@[simp] theorem isFinite_neg (x : IEEEFloat e m) : x.neg.isFinite = x.isFinite := (sameMag_neg x).isFinite
@[simp] theorem isZero_neg (x : IEEEFloat e m) : x.neg.isZero = x.isZero := (sameMag_neg x).isZero
@[simp] theorem isSubnormal_neg (x : IEEEFloat e m) : x.neg.isSubnormal = x.isSubnormal := (sameMag_neg x).isSubnormal
@[simp] theorem isNormal_neg (x : IEEEFloat e m) : x.neg.isNormal = x.isNormal := (sameMag_neg x).isNormal
@[simp] theorem isQuiet_neg (x : IEEEFloat e m) : x.neg.isQuiet = x.isQuiet := (sameMag_neg x).isQuiet
@[simp] theorem isNaN_abs (x : IEEEFloat e m) : x.abs.isNaN = x.isNaN := (sameMag_abs x).isNaN
@[simp] theorem isInf_abs (x : IEEEFloat e m) : x.abs.isInf = x.isInf := (sameMag_abs x).isInf
@[simp] theorem isFinite_abs (x : IEEEFloat e m) : x.abs.isFinite = x.isFinite := (sameMag_abs x).isFinite
@[simp] theorem isZero_abs (x : IEEEFloat e m) : x.abs.isZero = x.isZero := (sameMag_abs x).isZero
@[simp] theorem isSubnormal_abs (x : IEEEFloat e m) : x.abs.isSubnormal = x.isSubnormal := (sameMag_abs x).isSubnormal
@[simp] theorem isNormal_abs (x : IEEEFloat e m) : x.abs.isNormal = x.isNormal := (sameMag_abs x).isNormal
@[simp] theorem isQuiet_abs (x : IEEEFloat e m) : x.abs.isQuiet = x.isQuiet := (sameMag_abs x).isQuiet
@[simp] theorem isNaN_copySign (x y : IEEEFloat e m) : (x.copySign y).isNaN = x.isNaN := (sameMag_copySign x y).isNaN
@[simp] theorem isInf_copySign (x y : IEEEFloat e m) : (x.copySign y).isInf = x.isInf := (sameMag_copySign x y).isInf
@[simp] theorem isFinite_copySign (x y : IEEEFloat e m) : (x.copySign y).isFinite = x.isFinite :=
  (sameMag_copySign x y).isFinite
@[simp] theorem isZero_copySign (x y : IEEEFloat e m) : (x.copySign y).isZero = x.isZero := (sameMag_copySign x y).isZero
@[simp] theorem isSubnormal_copySign (x y : IEEEFloat e m) : (x.copySign y).isSubnormal = x.isSubnormal :=
  (sameMag_copySign x y).isSubnormal
@[simp] theorem isNormal_copySign (x y : IEEEFloat e m) : (x.copySign y).isNormal = x.isNormal :=
  (sameMag_copySign x y).isNormal

/-- The magnitude field (exponent and fraction together) is the pattern without its sign bit. -/
theorem toNat_mod (x : IEEEFloat e m) : x.toNat % 2 ^ (e + m) = x.biasedExp * 2 ^ m + x.frac := by
  have h := toNat_eq_fields x
  have hl := fields_lt (biasedExp_lt x) (frac_lt x)
  rw [h]; cases x.sign <;> simp [Nat.mod_eq_of_lt hl, Nat.add_assoc, Nat.add_mod_left]

/-- Patterns that differ at most in sign have the same magnitude field. -/
theorem SameMag.toNat_mod {x y : IEEEFloat e m} (h : SameMag x y) :
    x.toNat % 2 ^ (e + m) = y.toNat % 2 ^ (e + m) := by
  rw [IEEEFloat.toNat_mod, IEEEFloat.toNat_mod, h.biasedExp, h.frac]

/-- Negation flips the sign bit: `(-x).to_bits() = x.to_bits() ^ SIGN_MASK`. -/
theorem toNat_neg (x : IEEEFloat e m) :
    x.neg.toNat = if x.sign then x.toNat - 2 ^ (e + m) else x.toNat + 2 ^ (e + m) := by
  rw [toNat_eq_fields x.neg, toNat_eq_fields x]
  simp only [sign_neg, biasedExp_neg, frac_neg]
  cases x.sign <;> simp <;> omega

end IEEEFloat

end Aeneas.Std.IEEE
