module
public import Aeneas.Std.Float.Spec.Value
@[expose] public section

/-!
# Fields of a bit pattern, and the values of finite patterns

- `ofFields s b f` has sign `s`, biased exponent `b` and fraction `f` when they fit their fields.
- `toReal_ofFields`: its value is `±f · 2^qmin` (subnormal, `b = 0`) or
  `±(2^m + f) · 2^(qmin + b - 1)` (normal).
- `finite_repr`: every finite value is `±k · 2^q'` with `k < 2^(m+1)` and
  `qmin ≤ q' ≤ emax - m`, so it lies on the grid of some quantum and below `2^(emax+1)`.
-/

namespace Aeneas.Std.IEEE

namespace IEEEFloat

variable {e m : Nat}

/-- The all-ones exponent is twice the bias, plus one. -/
theorem expSpecial_eq (he : 1 ≤ e) : (expSpecial e : ℤ) = 2 * bias e + 1 := by
  unfold expSpecial bias
  have h : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : 1 ≤ 2 ^ (e - 1) := Nat.one_le_two_pow
  rw [h]; push_cast [Nat.sub_le_iff_le_add, hp, show 1 ≤ 2 * 2 ^ (e - 1) by omega]; ring

/-- The bit pattern of `ofFields`, when the fields fit. -/
theorem ofFields_toNat (s : Bool) {b f : Nat} (hb : b < 2 ^ e) (hf : f < 2 ^ m) :
    (ofFields (e := e) (m := m) s b f).toNat = (if s then 2 ^ (e + m) else 0) + b * 2 ^ m + f := by
  unfold ofFields ofBits toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hf]
  apply Nat.mod_eq_of_lt
  have hl : b * 2 ^ m + f < 2 ^ (e + m) := by
    calc b * 2 ^ m + f < (b + 1) * 2 ^ m := by rw [add_mul, one_mul]; omega
      _ ≤ 2 ^ e * 2 ^ m := Nat.mul_le_mul_right _ hb
      _ = 2 ^ (e + m) := (pow_add _ _ _).symm
  have h2 : 2 ^ (1 + e + m) = 2 * 2 ^ (e + m) := by
    rw [show 1 + e + m = (e + m) + 1 by omega, pow_succ]; ring
  rw [h2]; cases s <;> simp only [Bool.false_eq_true, reduceIte] <;> omega

/-- The fraction and exponent fields, read off the pattern of `ofFields`. -/
private theorem ofFields_toNat' (s : Bool) {b f : Nat} (hb : b < 2 ^ e) (hf : f < 2 ^ m) :
    (ofFields (e := e) (m := m) s b f).toNat = f + ((if s then 2 ^ e else 0) + b) * 2 ^ m := by
  rw [ofFields_toNat s hb hf]; cases s <;> simp only [Bool.false_eq_true, reduceIte] <;> ring

theorem ofFields_frac (s : Bool) {b f : Nat} (hb : b < 2 ^ e) (hf : f < 2 ^ m) :
    (ofFields (e := e) (m := m) s b f).frac = f := by
  unfold frac; rw [ofFields_toNat' s hb hf, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf]

theorem ofFields_biasedExp (s : Bool) {b f : Nat} (hb : b < 2 ^ e) (hf : f < 2 ^ m) :
    (ofFields (e := e) (m := m) s b f).biasedExp = b := by
  unfold biasedExp
  rw [ofFields_toNat' s hb hf, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hf, zero_add]
  cases s <;> simp [Nat.mod_eq_of_lt hb]

theorem ofFields_sign (s : Bool) {b f : Nat} (hb : b < 2 ^ e) (hf : f < 2 ^ m) :
    (ofFields (e := e) (m := m) s b f).sign = s := by
  unfold sign
  have hl : b * 2 ^ m + f < 2 ^ (e + m) := by
    calc b * 2 ^ m + f < (b + 1) * 2 ^ m := by rw [add_mul, one_mul]; omega
      _ ≤ 2 ^ e * 2 ^ m := Nat.mul_le_mul_right _ hb
      _ = 2 ^ (e + m) := (pow_add _ _ _).symm
  rw [ofFields_toNat s hb hf, Nat.shiftRight_eq_div_pow, add_assoc]
  cases s
  · simp [Nat.div_eq_of_lt hl]
  · simp only [reduceIte]
    rw [show 2 ^ (e + m) + (b * 2 ^ m + f) = (b * 2 ^ m + f) + 1 * 2 ^ (e + m) by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl]; rfl

theorem expSpecial_lt (e : Nat) : expSpecial e < 2 ^ e := by
  unfold expSpecial; have := Nat.two_pow_pos e; omega

/-- The value of a finite pattern, from its fields. -/
theorem toReal_eq_fields {x : IEEEFloat e m} (hb : x.biasedExp < expSpecial e) :
    x.toReal = signR x.sign * (if x.biasedExp = 0 then (x.frac : ℝ) else 2 ^ m + x.frac) *
      2 ^ (if x.biasedExp = 0 then qmin e m else qmin e m + x.biasedExp - 1) := by
  unfold toReal decode
  simp only [hb.ne, ↓reduceIte]
  by_cases h0 : x.biasedExp = 0
  · by_cases hf0 : x.frac = 0
    · simp [h0, hf0]
    · simp [h0, hf0, Located.toReal]
  · simp [h0, Located.toReal]

/-- The value of the pattern with given fields. -/
theorem toReal_ofFields (s : Bool) {b f : Nat} (hb : b < expSpecial e) (hf : f < 2 ^ m) :
    (ofFields (e := e) (m := m) s b f).toReal =
      signR s * (if b = 0 then (f : ℝ) else 2 ^ m + f) *
        2 ^ (if b = 0 then qmin e m else qmin e m + b - 1) := by
  have hb' : b < 2 ^ e := lt_trans hb (expSpecial_lt e)
  have h := ofFields_biasedExp (e := e) (m := m) s hb' hf
  rw [toReal_eq_fields (by rw [h]; exact hb), h, ofFields_sign s hb' hf, ofFields_frac s hb' hf]

theorem isFinite_ofFields (s : Bool) {b f : Nat} (hb : b < expSpecial e) (hf : f < 2 ^ m) :
    (ofFields (e := e) (m := m) s b f).isFinite = true := by
  have hb' : b < 2 ^ e := lt_trans hb (expSpecial_lt e)
  unfold isFinite; rw [ofFields_biasedExp s hb' hf]; simpa using hb.ne

/-- **Every finite value lies on a grid.** It is `±k · 2^q'` with `k < 2^(m+1)` and
`qmin ≤ q' ≤ emax - m`. -/
theorem finite_repr (he : 2 ≤ e) {x : IEEEFloat e m} (hx : x.isFinite = true) :
    ∃ k : ℕ, ∃ q' : ℤ, qmin e m ≤ q' ∧ q' ≤ emax e - m ∧ k < 2 ^ (m + 1) ∧
      x.toReal = signR x.sign * (k * 2 ^ q') := by
  have hb : x.biasedExp < expSpecial e := by
    have : x.biasedExp < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos e)
    unfold isFinite at hx; simp at hx; unfold expSpecial at *; omega
  have hf : x.frac < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  have hv := toReal_eq_fields hb
  have hE := expSpecial_eq (e := e) (by omega)
  have hbias : 1 ≤ bias e := by
    unfold bias; have : 2 ≤ 2 ^ (e - 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hbZ : (x.biasedExp : ℤ) < expSpecial e := by exact_mod_cast hb
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
  by_cases h0 : x.biasedExp = 0
  · refine ⟨x.frac, qmin e m, le_rfl, ?_, by omega, ?_⟩
    · unfold qmin emin emax; omega
    · rw [hv]; simp [h0, mul_assoc]
  · refine ⟨2 ^ m + x.frac, qmin e m + x.biasedExp - 1, by omega, ?_, by omega, ?_⟩
    · unfold qmin emin emax; omega
    · rw [hv]; simp [h0, mul_assoc]

/-- Every finite value is at most `(2^(m+1) - 1) · 2^(emax - m)` in magnitude. -/
theorem abs_toReal_le (he : 2 ≤ e) {x : IEEEFloat e m} (hx : x.isFinite = true) :
    |x.toReal| ≤ (2 ^ (m + 1) - 1) * 2 ^ (emax e - m) := by
  obtain ⟨k, q', -, hq', hk, hv⟩ := finite_repr he hx
  have hs : |signR x.sign| = 1 := by unfold signR; split <;> simp
  have hp : (0 : ℝ) < 2 ^ q' := zpow_pos (by norm_num) _
  rw [hv, abs_mul, hs, one_mul, abs_of_nonneg (by positivity)]
  have hkR : (k : ℝ) ≤ 2 ^ (m + 1) - 1 := by
    have : k + 1 ≤ 2 ^ (m + 1) := hk
    have : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have hqR : (2 : ℝ) ^ q' ≤ 2 ^ (emax e - m) := zpow_le_zpow_right₀ (by norm_num) hq'
  exact mul_le_mul hkR hqR hp.le (by linarith [show (1:ℝ) ≤ 2 ^ (m+1) from one_le_pow₀ (by norm_num)])

/-- The value of the largest finite pattern. -/
theorem toReal_maxFinite (he : 2 ≤ e) (s : Bool) :
    (maxFinite (e := e) (m := m) s).toReal = signR s * ((2 ^ (m + 1) - 1) * 2 ^ (emax e - m)) := by
  have hE := expSpecial_eq (e := e) (by omega)
  have hS : 3 ≤ expSpecial e := by
    unfold expSpecial
    have : 4 ≤ 2 ^ e := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    omega
  unfold maxFinite
  have h1 : expSpecial e - 1 ≠ 0 := by omega
  rw [toReal_ofFields s (by omega) (by have := Nat.two_pow_pos m; omega)]
  simp only [h1, ↓reduceIte]
  have hq : qmin e m + ((expSpecial e - 1 : ℕ) : ℤ) - 1 = emax e - m := by
    push_cast [show 1 ≤ expSpecial e by omega]; unfold qmin emin emax; omega
  rw [hq]
  have : ((2 ^ m - 1 : ℕ) : ℝ) = 2 ^ m - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [this, pow_succ]; ring

end IEEEFloat

end Aeneas.Std.IEEE
