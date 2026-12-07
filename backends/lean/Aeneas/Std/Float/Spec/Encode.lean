module
public import Aeneas.Std.Float.Spec.Fields
public import Aeneas.Std.Float.IEEE.Round
@[expose] public section

/-!
# What `encode` produces

`encode mode s n q` encodes `(-1)^s · n · 2^q`. When `n` is a magnitude rounded at a quantum
(`qmin ≤ q`, `n ≤ 2^(m+1)`, and `n ≥ 2^m` unless `q = qmin`), `encode_spec` says:
- below `2^(emax+1)` the result is the finite pattern of value `(-1)^s · n · 2^q` and sign `s`
  (a zero keeps the sign `s`);
- from `2^(emax+1)` on it is `overflow mode s`.
-/

namespace Aeneas.Std.IEEE

namespace IEEEFloat

variable {e m : Nat}

/-- `encode` after the carry: a magnitude below `2^(m+1)`. -/
def encodeBody (mode : Mode) (s : Bool) (n : Nat) (q : Int) : IEEEFloat e m :=
  if n < 2 ^ m then ofFields s 0 n
  else
    let bexp := (q - qmin e m + 1).toNat
    if bexp ≥ expSpecial e then overflow mode s
    else ofFields s bexp (n - 2 ^ m)

theorem encode_eq (mode : Mode) (s : Bool) (n : Nat) (q : Int) :
    encode (e := e) (m := m) mode s n q =
      if n = 2 ^ (m + 1) then encodeBody mode s (2 ^ m) (q + 1) else encodeBody mode s n q := by
  unfold encode encodeBody
  by_cases h : n = 2 ^ (m + 1) <;> simp only [h, ↓reduceIte]

/-- The value of a pattern below `2^(emax+1)`, or the overflow. -/
def Encodes (mode : Mode) (s : Bool) (v : ℝ) (r : IEEEFloat e m) : Prop :=
  (|v| < 2 ^ (emax e + 1) → r.isFinite = true ∧ r.sign = s ∧ r.toReal = v) ∧
  (2 ^ (emax e + 1) ≤ |v| → r = overflow mode s)

private theorem two_zpow_pos (q : ℤ) : (0 : ℝ) < 2 ^ q := zpow_pos (by norm_num) _

private theorem natpow_zpow (k : ℕ) (q : ℤ) : (2 : ℝ) ^ k * 2 ^ q = 2 ^ ((k : ℤ) + q) := by
  rw [zpow_add₀ (by norm_num), zpow_natCast]

theorem encodeBody_spec (he : 1 ≤ e) (mode : Mode) (s : Bool) {n : ℕ} {q : ℤ}
    (hq : qmin e m ≤ q) (hn : n < 2 ^ (m + 1)) (hnorm : q = qmin e m ∨ 2 ^ m ≤ n) :
    Encodes mode s (signR s * (n * 2 ^ q)) (encodeBody (e := e) (m := m) mode s n q) := by
  have habs : |signR s * ((n : ℝ) * 2 ^ q)| = n * 2 ^ q := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (two_zpow_pos q).le)]
    unfold signR; split <;> simp
  rw [Encodes, habs]
  have hE := expSpecial_eq (e := e) he
  have hbias : 0 ≤ bias e := by unfold bias; have := Nat.one_le_two_pow (n := e - 1); omega
  have hp := two_zpow_pos q
  have hnR : (n : ℝ) < 2 ^ (m + 1) := by exact_mod_cast hn
  unfold encodeBody
  by_cases hsub : n < 2 ^ m
  · have hq0 : q = qmin e m := hnorm.resolve_right (by omega)
    have hE0 : 0 < expSpecial e := by omega
    simp only [hsub, ↓reduceIte]
    -- `n · 2^qmin < 2^(m + qmin) = 2^emin ≤ 2^(emax + 1)`
    have hlt : (n : ℝ) * 2 ^ q < 2 ^ (emax e + 1) := by
      have hnR' : (n : ℝ) < 2 ^ m := by exact_mod_cast hsub
      calc (n : ℝ) * 2 ^ q < 2 ^ m * 2 ^ q := mul_lt_mul_of_pos_right hnR' hp
        _ = 2 ^ ((m : ℤ) + q) := natpow_zpow _ _
        _ ≤ 2 ^ (emax e + 1) := zpow_le_zpow_right₀ (by norm_num) (by
            rw [hq0]; unfold qmin emin emax; omega)
    refine ⟨fun _ => ⟨isFinite_ofFields s hE0 hsub,
      ofFields_sign s (Nat.two_pow_pos e) hsub, ?_⟩, fun h => absurd h (not_le.mpr hlt)⟩
    rw [toReal_ofFields s hE0 hsub]; simp [hq0, mul_assoc]
  · simp only [hsub, ↓reduceIte]
    have hn1 : 2 ^ m ≤ n := by omega
    have hn1R : (2 : ℝ) ^ m ≤ n := by exact_mod_cast hn1
    set b := (q - qmin e m + 1).toNat with hb
    have hbZ : (b : ℤ) = q - qmin e m + 1 := by rw [hb]; omega
    -- the threshold, on the exponent
    have hiff : b < expSpecial e ↔ q + m ≤ emax e := by
      have : (b : ℤ) < expSpecial e ↔ q + m ≤ emax e := by
        rw [hbZ, hE]; unfold qmin emin emax; omega
      exact_mod_cast this
    by_cases hov : b ≥ expSpecial e
    · simp only [hov, ↓reduceIte]
      refine ⟨fun h => absurd h (not_lt.mpr ?_), fun _ => trivial⟩
      have : emax e + 1 ≤ (m : ℤ) + q := by have := mt hiff.mpr (by omega); omega
      calc (2 : ℝ) ^ (emax e + 1) ≤ 2 ^ ((m : ℤ) + q) := zpow_le_zpow_right₀ (by norm_num) this
        _ = 2 ^ m * 2 ^ q := (natpow_zpow _ _).symm
        _ ≤ n * 2 ^ q := mul_le_mul_of_nonneg_right hn1R hp.le
    · simp only [hov, ↓reduceIte]
      have hlt : b < expSpecial e := by omega
      have hf : n - 2 ^ m < 2 ^ m := by rw [pow_succ] at hn; omega
      have hb0 : b ≠ 0 := by omega
      have hval : (n : ℝ) * 2 ^ q < 2 ^ (emax e + 1) :=
        calc (n : ℝ) * 2 ^ q < 2 ^ (m + 1) * 2 ^ q := mul_lt_mul_of_pos_right hnR hp
          _ = 2 ^ (((m + 1 : ℕ) : ℤ) + q) := natpow_zpow _ _
          _ ≤ 2 ^ (emax e + 1) := zpow_le_zpow_right₀ (by norm_num) (by
              have := hiff.mp hlt; push_cast; omega)
      refine ⟨fun _ => ⟨isFinite_ofFields s hlt hf,
        ofFields_sign s (lt_trans hlt (expSpecial_lt e)) hf, ?_⟩,
        fun h => absurd h (not_le.mpr hval)⟩
      rw [toReal_ofFields s hlt hf]
      simp only [hb0, ↓reduceIte]
      rw [show qmin e m + (b : ℤ) - 1 = q by omega, Nat.cast_sub hn1]
      push_cast; ring

/-- **What `encode` produces** from a magnitude `n` rounded at the quantum `q`. -/
theorem encode_spec (he : 1 ≤ e) (mode : Mode) (s : Bool) {n : ℕ} {q : ℤ}
    (hq : qmin e m ≤ q) (hn : n ≤ 2 ^ (m + 1)) (hnorm : q = qmin e m ∨ 2 ^ m ≤ n) :
    Encodes mode s (signR s * (n * 2 ^ q)) (encode (e := e) (m := m) mode s n q) := by
  rw [encode_eq]
  by_cases hc : n = 2 ^ (m + 1)
  · simp only [hc, ↓reduceIte]
    have h := encodeBody_spec (e := e) (m := m) he mode s (n := 2 ^ m) (q := q + 1) (by omega)
      (Nat.pow_lt_pow_right (by norm_num) (by omega)) (Or.inr le_rfl)
    have hv : ((2 ^ m : ℕ) : ℝ) * 2 ^ (q + 1) = ((2 ^ (m + 1) : ℕ) : ℝ) * 2 ^ q := by
      rw [zpow_add_one₀ (by norm_num)]; push_cast; ring
    rwa [hv] at h
  · simp only [hc, ↓reduceIte]
    exact encodeBody_spec he mode s hq (by omega) hnorm

end IEEEFloat

end Aeneas.Std.IEEE
