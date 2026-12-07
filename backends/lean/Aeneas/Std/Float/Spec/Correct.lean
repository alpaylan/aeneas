module
public import Aeneas.Std.Float.Spec.Encode
public import Aeneas.Std.Float.Spec.Round
@[expose] public section

/-!
# `roundReal` is the correctly rounded value (IEEE 754-2019 §4.3, §7.4)

For a nonzero real `v` and a format with `2 ≤ e`:

- `roundReal_rdn`, `roundReal_rup`: the result is the greatest (least) finite value `≤ v`
  (`≥ v`); when there is none, it is the infinity of that side.
- `roundReal_rtz_eq`: toward zero is `rup` for negative `v` and `rdn` for positive `v`.
- `roundReal_nearest`: for `rne` and `rna`, a finite result is at least as close to `v` as any
  finite value; `roundReal_nearest_inf`: the result is infinite exactly when
  `|v| ≥ (2^(m+1) - 1/2) · 2^(emax - m)`, the midpoint between the largest finite value and
  `2^(emax+1)`.
- `roundReal_rne_tie`, `roundReal_rna_tie`: on a tie, `rne` picks the even multiple of the
  quantum and `rna` the larger magnitude.
- `roundReal_sign`: a finite result has the sign of `v`, also when it underflows to zero.

The proofs go through one fact about the format, `finite_gap`: no finite value lies strictly
between the two multiples of the quantum `2^(ulpExp v)` around `|v|`.
-/

namespace Aeneas.Std.IEEE

namespace IEEEFloat

variable {e m : Nat}

/-! ## The quantum at a real, and the grid around it -/

/-- The exponent of the unit in the last place of the format at `v`. -/
noncomputable def ulpExp (v : ℝ) : ℤ := quantum (e := e) (m := m) (Int.log 2 |v|)

/-- `|v|` rounded down to the grid of its quantum. -/
noncomputable def gridBelow (v : ℝ) : ℝ :=
  ⌊|v| / 2 ^ ulpExp (e := e) (m := m) v⌋₊ * 2 ^ ulpExp (e := e) (m := m) v

/-- `|v|` rounded up to the grid of its quantum. -/
noncomputable def gridAbove (v : ℝ) : ℝ :=
  ⌈|v| / 2 ^ ulpExp (e := e) (m := m) v⌉₊ * 2 ^ ulpExp (e := e) (m := m) v

theorem roundReal_def (mode : Mode) (v : ℝ) :
    roundReal (e := e) (m := m) mode v =
      encode mode (decide (v < 0))
        (gridRound mode (decide (v < 0)) (|v| / 2 ^ ulpExp (e := e) (m := m) v))
        (ulpExp (e := e) (m := m) v) := rfl

private theorem two_zpow_pos (q : ℤ) : (0 : ℝ) < 2 ^ q := zpow_pos (by norm_num) _

private theorem natpow_zpow (k : ℕ) (q : ℤ) : (2 : ℝ) ^ k * 2 ^ q = 2 ^ ((k : ℤ) + q) := by
  rw [zpow_add₀ (by norm_num), zpow_natCast]

section grid

variable {v : ℝ}

theorem log_bounds (hv : v ≠ 0) :
    (2 : ℝ) ^ Int.log 2 |v| ≤ |v| ∧ |v| < 2 ^ (Int.log 2 |v| + 1) := by
  have ha : 0 < |v| := abs_pos.mpr hv
  have h1 := Int.zpow_log_le_self (b := 2) (by norm_num) ha
  have h2 := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |v|
  push_cast at h1 h2
  exact ⟨h1, h2⟩

theorem ulpExp_ge : qmin e m ≤ ulpExp (e := e) (m := m) v := le_max_right _ _

theorem ulpExp_ge_log : Int.log 2 |v| - m ≤ ulpExp (e := e) (m := m) v := le_max_left _ _

theorem ulpExp_eq (h : ulpExp (e := e) (m := m) v ≠ qmin e m) :
    ulpExp (e := e) (m := m) v = Int.log 2 |v| - m := by
  unfold ulpExp quantum at *; omega

/-- `|v|` is less than `2^(m+1)` quanta. -/
theorem scaled_lt (hv : v ≠ 0) : |v| / 2 ^ ulpExp (e := e) (m := m) v < 2 ^ (m + 1) := by
  rw [div_lt_iff₀ (two_zpow_pos _), natpow_zpow]
  exact lt_of_lt_of_le (log_bounds hv).2
    (zpow_le_zpow_right₀ (by norm_num) (by have := ulpExp_ge_log (e := e) (m := m) (v := v); push_cast; omega))

/-- Above the subnormal range, `|v|` is at least `2^m` quanta. -/
theorem scaled_ge (hv : v ≠ 0) (hq : ulpExp (e := e) (m := m) v ≠ qmin e m) :
    2 ^ m ≤ |v| / 2 ^ ulpExp (e := e) (m := m) v := by
  rw [le_div_iff₀ (two_zpow_pos _), natpow_zpow, ulpExp_eq hq]
  simpa using (log_bounds hv).1

theorem scaled_nonneg : 0 ≤ |v| / 2 ^ ulpExp (e := e) (m := m) v :=
  div_nonneg (abs_nonneg v) (two_zpow_pos _).le

theorem gridBelow_le : gridBelow (e := e) (m := m) v ≤ |v| := by
  unfold gridBelow
  rw [← le_div_iff₀ (two_zpow_pos _)]; exact Nat.floor_le scaled_nonneg

theorem le_gridAbove : |v| ≤ gridAbove (e := e) (m := m) v := by
  unfold gridAbove
  rw [← div_le_iff₀ (two_zpow_pos _)]; exact Nat.le_ceil _

theorem gridBelow_nonneg : 0 ≤ gridBelow (e := e) (m := m) v :=
  mul_nonneg (Nat.cast_nonneg _) (two_zpow_pos _).le

/-- When `|v|` is on the grid, both neighbours are `|v|`. -/
theorem gridBelow_eq_of_le (h : gridAbove (e := e) (m := m) v ≤ |v|) :
    gridBelow (e := e) (m := m) v = |v| := by
  have hp := two_zpow_pos (ulpExp (e := e) (m := m) v)
  unfold gridAbove at h
  set t := |v| / 2 ^ ulpExp (e := e) (m := m) v with ht
  have hc : (⌈t⌉₊ : ℝ) ≤ t := by rw [ht, le_div_iff₀ hp]; exact h
  have heq : (⌈t⌉₊ : ℝ) = t := le_antisymm hc (Nat.le_ceil t)
  unfold gridBelow; rw [← ht, ← heq, Nat.floor_natCast, heq, ht, div_mul_cancel₀ _ hp.ne']

theorem gridAbove_eq_of_le (h : |v| ≤ gridBelow (e := e) (m := m) v) :
    gridAbove (e := e) (m := m) v = |v| := by
  have hp := two_zpow_pos (ulpExp (e := e) (m := m) v)
  unfold gridBelow at h
  set t := |v| / 2 ^ ulpExp (e := e) (m := m) v with ht
  have hc : t ≤ (⌊t⌋₊ : ℝ) := by rw [ht, div_le_iff₀ hp]; exact h
  have heq : (⌊t⌋₊ : ℝ) = t := le_antisymm (Nat.floor_le scaled_nonneg) hc
  unfold gridAbove; rw [← ht, ← heq, Nat.ceil_natCast, heq, ht, div_mul_cancel₀ _ hp.ne']

/-- **The gap.** A nonnegative `k · 2^q'` with `k < 2^(m+1)` and `q' ≥ qmin` (as every finite
magnitude is) is not strictly between the grid neighbours of `|v|`. -/
theorem grid_gap (hv : v ≠ 0) {k : ℕ} {q' : ℤ} (hq' : qmin e m ≤ q') (hk : k < 2 ^ (m + 1)) :
    (k : ℝ) * 2 ^ q' ≤ gridBelow (e := e) (m := m) v ∨
      gridAbove (e := e) (m := m) v ≤ k * 2 ^ q' := by
  unfold gridBelow gridAbove
  set q := ulpExp (e := e) (m := m) v with hqdef
  set t := |v| / 2 ^ q
  have hp := two_zpow_pos q
  by_cases hqq : q ≤ q'
  · -- `k · 2^q'` is itself on the grid of `q`
    have hw : (k : ℝ) * 2 ^ q' = ((k * 2 ^ (q' - q).toNat : ℕ) : ℝ) * 2 ^ q := by
      push_cast; rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 2; omega
    rw [hw]
    rcases le_total ((k * 2 ^ (q' - q).toNat : ℕ) : ℝ) t with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_floor h) hp.le)
    · exact Or.inr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.ceil_le.mpr h) hp.le)
  · -- a finer quantum: the value is below the binade of `v`
    left
    have hq : q ≠ qmin e m := by omega
    have hf : (2 ^ m : ℝ) ≤ ⌊t⌋₊ := by
      have := Nat.le_floor (n := 2 ^ m) (a := t) (by push_cast; exact scaled_ge hv hq)
      exact_mod_cast this
    have hkR : (k : ℝ) < 2 ^ (m + 1) := by exact_mod_cast hk
    calc (k : ℝ) * 2 ^ q' ≤ 2 ^ (m + 1) * 2 ^ q' :=
          mul_le_mul_of_nonneg_right hkR.le (two_zpow_pos _).le
      _ = 2 ^ ((((m + 1 : ℕ) : ℤ)) + q') := natpow_zpow _ _
      _ ≤ 2 ^ ((m : ℤ) + q) := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
      _ = 2 ^ m * 2 ^ q := (natpow_zpow _ _).symm
      _ ≤ ⌊t⌋₊ * 2 ^ q := mul_le_mul_of_nonneg_right hf hp.le

end grid

/-! ## Finite values, seen from the side of `v` -/

theorem signR_mul_self (s : Bool) : signR s * signR s = 1 := by unfold signR; split <;> norm_num

theorem abs_signR (s : Bool) : |signR s| = 1 := by unfold signR; split <;> simp

/-- `w - v`, measured in the direction of `v`. -/
theorem abs_sub_eq {v : ℝ} (w : ℝ) :
    |w - v| = |signR (decide (v < 0)) * w - (|v|)| := by
  have h := signR_mul_abs (v := v)
  calc |w - v| = |signR (decide (v < 0)) * (signR (decide (v < 0)) * w - (|v|))| := by
        rw [mul_sub, ← mul_assoc, signR_mul_self, one_mul, h]
    _ = _ := by rw [abs_mul, abs_signR, one_mul]

theorem isFinite_inf (s : Bool) : (inf (e := e) (m := m) s).isFinite = false := by
  unfold inf isFinite
  rw [ofFields_biasedExp s (expSpecial_lt e) (Nat.two_pow_pos m)]; simp

theorem isFinite_maxFinite (he : 1 ≤ e) (s : Bool) :
    (maxFinite (e := e) (m := m) s).isFinite = true := by
  have : 1 ≤ expSpecial e := by
    have := expSpecial_eq (e := e) he
    have : 0 ≤ bias e := by unfold bias; have := Nat.one_le_two_pow (n := e - 1); omega
    omega
  exact isFinite_ofFields s (by omega) (by have := Nat.two_pow_pos m; omega)

/-- **No finite value lies strictly between the grid neighbours of `|v|`**, seen from the side
of `v`. -/
theorem finite_gap (he : 2 ≤ e) {v : ℝ} (hv : v ≠ 0) {x : IEEEFloat e m}
    (hx : x.isFinite = true) :
    signR (decide (v < 0)) * x.toReal ≤ gridBelow (e := e) (m := m) v ∨
      gridAbove (e := e) (m := m) v ≤ signR (decide (v < 0)) * x.toReal := by
  obtain ⟨k, q', hq', -, hk, hval⟩ := finite_repr he hx
  have hw : (0 : ℝ) ≤ k * 2 ^ q' := mul_nonneg (Nat.cast_nonneg _) (two_zpow_pos _).le
  rw [hval, ← mul_assoc]
  by_cases hs : x.sign = decide (v < 0)
  · rw [hs, signR_mul_self, one_mul]; exact grid_gap hv hq' hk
  · left
    have : signR (decide (v < 0)) * signR x.sign = -1 := by
      revert hs; unfold signR; cases x.sign <;> cases decide (v < 0) <;> simp
    rw [this]; linarith [gridBelow_nonneg (e := e) (m := m) (v := v)]

/-- The largest finite magnitude, `(2^(m+1) - 1) · 2^(emax - m)`. -/
noncomputable def maxReal : ℝ := (2 ^ (m + 1) - 1) * 2 ^ (emax e - m)

theorem maxReal_lt : maxReal (e := e) (m := m) < 2 ^ (emax e + 1) := by
  unfold maxReal
  rw [sub_mul, one_mul, natpow_zpow, show ((m + 1 : ℕ) : ℤ) + (emax e - m) = emax e + 1 by
    push_cast; ring]
  linarith [two_zpow_pos (emax e - m)]

theorem signR_mul_toReal_le (he : 2 ≤ e) (s : Bool) {x : IEEEFloat e m}
    (hx : x.isFinite = true) : signR s * x.toReal ≤ maxReal (e := e) (m := m) := by
  calc signR s * x.toReal ≤ |signR s * x.toReal| := le_abs_self _
    _ = |x.toReal| := by rw [abs_mul, abs_signR, one_mul]
    _ ≤ _ := abs_toReal_le he hx

/-! ## The value `roundReal` encodes -/

section value

variable {v : ℝ}

theorem gridRound_cases (mode : Mode) (s : Bool) (t : ℝ) :
    gridRound mode s t = ⌊t⌋₊ ∨ gridRound mode s t = ⌈t⌉₊ := by
  have hup : (1 / 2 : ℝ) ≤ t - ⌊t⌋₊ → ⌈t⌉₊ = ⌊t⌋₊ + 1 := fun h =>
    (Nat.ceil_eq_iff (by omega)).mpr ⟨by simp; linarith, by
      push_cast; exact (Nat.lt_floor_add_one t).le⟩
  unfold gridRound
  cases mode <;> cases s <;> simp only [Bool.false_eq_true, reduceIte] <;> (try split_ifs) <;>
    first
    | exact Or.inl rfl
    | exact Or.inl trivial
    | exact Or.inr trivial
    | exact Or.inr (hup (by linarith)).symm

/-- The rounded magnitude of `v`, in quanta, and its encoding. -/
theorem roundReal_encodes (he : 1 ≤ e) (mode : Mode) (hv : v ≠ 0) :
    Encodes mode (decide (v < 0))
      (signR (decide (v < 0)) * (gridRound mode (decide (v < 0))
        (|v| / 2 ^ ulpExp (e := e) (m := m) v) * 2 ^ ulpExp (e := e) (m := m) v))
      (roundReal (e := e) (m := m) mode v) := by
  rw [roundReal_def]
  have hlt := scaled_lt (e := e) (m := m) hv
  have hge := scaled_ge (e := e) (m := m) hv
  have hcases := gridRound_cases mode (decide (v < 0)) (|v| / 2 ^ ulpExp (e := e) (m := m) v)
  generalize |v| / 2 ^ ulpExp (e := e) (m := m) v = t at *
  have hc : ⌈t⌉₊ ≤ 2 ^ (m + 1) := Nat.ceil_le.mpr (by exact_mod_cast hlt.le)
  have hfc : ⌊t⌋₊ ≤ ⌈t⌉₊ := Nat.floor_le_ceil t
  apply encode_spec he mode _ ulpExp_ge
  · rcases hcases with h | h <;> rw [h] <;> omega
  · by_cases hq : ulpExp (e := e) (m := m) v = qmin e m
    · exact Or.inl hq
    · right
      have := Nat.le_floor (n := 2 ^ m) (a := t) (by push_cast; exact hge hq)
      rcases hcases with h | h <;> rw [h] <;> omega

/-- **Signed zeros.** A finite result has the sign of `v`; in particular a result that
underflows to zero is `+0` for positive `v` and `-0` for negative `v`. -/
theorem roundReal_sign (he : 1 ≤ e) (mode : Mode) (hv : v ≠ 0)
    (hr : (roundReal (e := e) (m := m) mode v).isFinite = true) :
    (roundReal (e := e) (m := m) mode v).sign = decide (v < 0) := by
  obtain ⟨h1, h2⟩ := roundReal_encodes (e := e) (m := m) he mode hv
  by_cases hB : |signR (decide (v < 0)) * (gridRound mode (decide (v < 0))
      (|v| / 2 ^ ulpExp (e := e) (m := m) v) * 2 ^ ulpExp (e := e) (m := m) v)| < 2 ^ (emax e + 1)
  · exact (h1 hB).2.1
  · rw [h2 (not_lt.mp hB)] at hr ⊢
    cases mode <;> cases hs : decide (v < 0) <;> simp only [overflow] at hr ⊢ <;>
      simp [hs, isFinite_inf] at hr ⊢ <;>
      exact ofFields_sign _ (lt_trans (by
        have := Nat.one_lt_two_pow (n := e) (by omega); unfold expSpecial; omega) (expSpecial_lt e))
        (by have := Nat.two_pow_pos m; omega)

end value

/-! ## Directed rounding -/

section directed

variable {v : ℝ}

private theorem abs_signR_mul (s : Bool) {w : ℝ} (hw : 0 ≤ w) : |signR s * w| = w := by
  rw [abs_mul, abs_signR, one_mul, abs_of_nonneg hw]

/-- Rounding to the grid point below `|v|`, overflowing to the largest finite value: the result
is the greatest finite value not past `|v|`, from the side of `v`. -/
theorem round_below (he : 2 ≤ e) (mode : Mode) (hv : v ≠ 0)
    (hn : gridRound mode (decide (v < 0)) (|v| / 2 ^ ulpExp (e := e) (m := m) v) =
      ⌊|v| / 2 ^ ulpExp (e := e) (m := m) v⌋₊)
    (hov : overflow (e := e) (m := m) mode (decide (v < 0)) = maxFinite (decide (v < 0))) :
    (roundReal (e := e) (m := m) mode v).isFinite = true ∧
      signR (decide (v < 0)) * (roundReal (e := e) (m := m) mode v).toReal ≤ |v| ∧
      ∀ x : IEEEFloat e m, x.isFinite = true → signR (decide (v < 0)) * x.toReal ≤ |v| →
        signR (decide (v < 0)) * x.toReal ≤
          signR (decide (v < 0)) * (roundReal (e := e) (m := m) mode v).toReal := by
  obtain ⟨h1, h2⟩ := roundReal_encodes (e := e) (m := m) (by omega) mode hv
  rw [hn] at h1 h2
  have hG : (⌊|v| / 2 ^ ulpExp (e := e) (m := m) v⌋₊ : ℝ) * 2 ^ ulpExp (e := e) (m := m) v =
    gridBelow (e := e) (m := m) v := rfl
  rw [hG, abs_signR_mul _ gridBelow_nonneg] at h1 h2
  by_cases hB : gridBelow (e := e) (m := m) v < 2 ^ (emax e + 1)
  · obtain ⟨hf, -, hval⟩ := h1 hB
    rw [hval, ← mul_assoc, signR_mul_self, one_mul]
    refine ⟨hf, gridBelow_le, fun x hx hxv => ?_⟩
    rcases finite_gap he hv hx with h | h
    · exact h
    · have := gridBelow_eq_of_le (le_trans h hxv); linarith
  · have hr := h2 (not_lt.mp hB)
    rw [hr, hov, toReal_maxFinite he, ← mul_assoc, signR_mul_self, one_mul]
    refine ⟨isFinite_maxFinite (by omega) _, ?_, fun x hx _ => signR_mul_toReal_le he _ hx⟩
    have := maxReal_lt (e := e) (m := m); unfold maxReal at this
    linarith [gridBelow_le (e := e) (m := m) (v := v)]

/-- Rounding to the grid point above `|v|`, overflowing to infinity: a finite result is the
least finite value not before `|v|`; an infinite one means there is none. -/
theorem round_above (he : 2 ≤ e) (mode : Mode) (hv : v ≠ 0)
    (hn : gridRound mode (decide (v < 0)) (|v| / 2 ^ ulpExp (e := e) (m := m) v) =
      ⌈|v| / 2 ^ ulpExp (e := e) (m := m) v⌉₊)
    (hov : overflow (e := e) (m := m) mode (decide (v < 0)) = inf (decide (v < 0))) :
    ((roundReal (e := e) (m := m) mode v).isFinite = true →
      |v| ≤ signR (decide (v < 0)) * (roundReal (e := e) (m := m) mode v).toReal ∧
      ∀ x : IEEEFloat e m, x.isFinite = true → |v| ≤ signR (decide (v < 0)) * x.toReal →
        signR (decide (v < 0)) * (roundReal (e := e) (m := m) mode v).toReal ≤
          signR (decide (v < 0)) * x.toReal) ∧
    ((roundReal (e := e) (m := m) mode v).isFinite = false →
      roundReal (e := e) (m := m) mode v = inf (decide (v < 0)) ∧
      ∀ x : IEEEFloat e m, x.isFinite = true → signR (decide (v < 0)) * x.toReal < |v|) := by
  obtain ⟨h1, h2⟩ := roundReal_encodes (e := e) (m := m) (by omega) mode hv
  rw [hn] at h1 h2
  have hG : (⌈|v| / 2 ^ ulpExp (e := e) (m := m) v⌉₊ : ℝ) * 2 ^ ulpExp (e := e) (m := m) v =
    gridAbove (e := e) (m := m) v := rfl
  rw [hG, abs_signR_mul _ (le_trans (abs_nonneg v) le_gridAbove)] at h1 h2
  by_cases hB : gridAbove (e := e) (m := m) v < 2 ^ (emax e + 1)
  · obtain ⟨hf, -, hval⟩ := h1 hB
    rw [hval, ← mul_assoc, signR_mul_self, one_mul]
    refine ⟨fun _ => ⟨le_gridAbove, fun x hx hxv => ?_⟩, fun h => by rw [hf] at h; cases h⟩
    rcases finite_gap he hv hx with h | h
    · have := gridAbove_eq_of_le (le_trans hxv h); linarith
    · exact h
  · have hr := h2 (not_lt.mp hB)
    rw [hr, hov]
    refine ⟨fun h => absurd h (by rw [isFinite_inf]; decide), fun _ => ⟨rfl, fun x hx => ?_⟩⟩
    by_contra hc
    rcases finite_gap he hv hx with h | h
    · have := gridAbove_eq_of_le (le_trans (not_lt.mp hc) h)
      have := signR_mul_toReal_le he (decide (v < 0)) hx; have := maxReal_lt (e := e) (m := m)
      linarith [le_gridAbove (e := e) (m := m) (v := v)]
    · have := signR_mul_toReal_le he (decide (v < 0)) hx; have := maxReal_lt (e := e) (m := m)
      linarith

private theorem signR_false : signR false = 1 := rfl
private theorem signR_true : signR true = -1 := rfl

/-- **Rounding toward `-∞`.** A finite result is the greatest finite value `≤ v`; an infinite
result is `-∞`, and then every finite value is `> v`. -/
theorem roundReal_rdn (he : 2 ≤ e) (hv : v ≠ 0) :
    ((roundReal (e := e) (m := m) .rdn v).isFinite = true →
      (roundReal (e := e) (m := m) .rdn v).toReal ≤ v ∧
      ∀ x : IEEEFloat e m, x.isFinite = true → x.toReal ≤ v →
        x.toReal ≤ (roundReal (e := e) (m := m) .rdn v).toReal) ∧
    ((roundReal (e := e) (m := m) .rdn v).isFinite = false →
      roundReal (e := e) (m := m) .rdn v = inf true ∧
      ∀ x : IEEEFloat e m, x.isFinite = true → v < x.toReal) := by
  by_cases hs : v < 0
  · have hd : decide (v < 0) = true := decide_eq_true hs
    obtain ⟨h1, h2⟩ := round_above (e := e) (m := m) he .rdn hv (by rw [hd]; rfl) (by rw [hd]; rfl)
    rw [hd, signR_true, abs_of_neg hs] at h1 h2
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · obtain ⟨ha, hb⟩ := h1 hf
      exact ⟨by linarith, fun x hx hxv => by linarith [hb x hx (by linarith)]⟩
    · obtain ⟨ha, hb⟩ := h2 hf
      exact ⟨ha, fun x hx => by linarith [hb x hx]⟩
  · have hd : decide (v < 0) = false := decide_eq_false hs
    have hv' : 0 < v := lt_of_le_of_ne (not_lt.mp hs) (Ne.symm hv)
    obtain ⟨hf, ha, hb⟩ := round_below (e := e) (m := m) he .rdn hv (by rw [hd]; rfl)
      (by rw [hd]; rfl)
    rw [hd, signR_false, abs_of_pos hv'] at ha hb
    simp only [one_mul] at ha hb
    exact ⟨fun _ => ⟨ha, hb⟩, fun h => by rw [hf] at h; cases h⟩

/-- **Rounding toward `+∞`.** A finite result is the least finite value `≥ v`; an infinite
result is `+∞`, and then every finite value is `< v`. -/
theorem roundReal_rup (he : 2 ≤ e) (hv : v ≠ 0) :
    ((roundReal (e := e) (m := m) .rup v).isFinite = true →
      v ≤ (roundReal (e := e) (m := m) .rup v).toReal ∧
      ∀ x : IEEEFloat e m, x.isFinite = true → v ≤ x.toReal →
        (roundReal (e := e) (m := m) .rup v).toReal ≤ x.toReal) ∧
    ((roundReal (e := e) (m := m) .rup v).isFinite = false →
      roundReal (e := e) (m := m) .rup v = inf false ∧
      ∀ x : IEEEFloat e m, x.isFinite = true → x.toReal < v) := by
  by_cases hs : v < 0
  · have hd : decide (v < 0) = true := decide_eq_true hs
    obtain ⟨hf, ha, hb⟩ := round_below (e := e) (m := m) he .rup hv (by rw [hd]; rfl)
      (by rw [hd]; rfl)
    rw [hd, signR_true, abs_of_neg hs] at ha hb
    refine ⟨fun _ => ⟨by linarith, fun x hx hxv => by linarith [hb x hx (by linarith)]⟩,
      fun h => by rw [hf] at h; cases h⟩
  · have hd : decide (v < 0) = false := decide_eq_false hs
    have hv' : 0 < v := lt_of_le_of_ne (not_lt.mp hs) (Ne.symm hv)
    obtain ⟨h1, h2⟩ := round_above (e := e) (m := m) he .rup hv (by rw [hd]; rfl) (by rw [hd]; rfl)
    rw [hd, signR_false, abs_of_pos hv'] at h1 h2
    simp only [one_mul] at h1 h2
    exact ⟨h1, h2⟩

/-- `encode` depends on the mode only through the overflow. -/
theorem encode_congr {mode mode' : Mode} {s : Bool} (h : overflow (e := e) (m := m) mode s =
    overflow mode' s) (n : ℕ) (q : ℤ) :
    encode (e := e) (m := m) mode s n q = encode mode' s n q := by
  unfold encode; simp only [h]

/-- **Rounding toward zero** is rounding toward `+∞` for negative `v` and toward `-∞` for
positive `v`. -/
theorem roundReal_rtz_eq (v : ℝ) :
    roundReal (e := e) (m := m) .rtz v =
      if v < 0 then roundReal (e := e) (m := m) .rup v else roundReal .rdn v := by
  unfold roundReal
  by_cases hs : v < 0 <;> simp only [hs, decide_true, decide_false, ↓reduceIte] <;>
    exact encode_congr rfl _ _

end directed

/-! ## Rounding to nearest -/

section nearest

variable {v : ℝ} {mode : Mode}

private theorem ceil_eq_succ {t : ℝ} (h : (⌊t⌋₊ : ℝ) < t) : ⌈t⌉₊ = ⌊t⌋₊ + 1 :=
  (Nat.ceil_eq_iff (by omega)).mpr ⟨by simpa using h, by
    push_cast; exact (Nat.lt_floor_add_one t).le⟩

/-- How a nearest mode rounds: down below the midpoint, up above it; at the midpoint `rna`
goes up and `rne` to the even neighbour. -/
theorem gridRound_near (hmode : mode = .rne ∨ mode = .rna) (s : Bool) (t : ℝ) :
    (t - ⌊t⌋₊ < 1 / 2 → gridRound mode s t = ⌊t⌋₊) ∧
    (1 / 2 < t - ⌊t⌋₊ → gridRound mode s t = ⌊t⌋₊ + 1) ∧
    (t - ⌊t⌋₊ = 1 / 2 → (mode = .rna → gridRound mode s t = ⌊t⌋₊ + 1) ∧
      (mode = .rne → gridRound mode s t % 2 = 0)) ∧
    (gridRound mode s t = ⌊t⌋₊ ∨ gridRound mode s t = ⌊t⌋₊ + 1) := by
  rcases hmode with rfl | rfl <;> unfold gridRound <;> dsimp only
  · refine ⟨fun h => by simp only [h, ↓reduceIte],
      fun h => by simp only [not_lt.mpr h.le, h, ↓reduceIte],
      fun h => ⟨(fun h' => by cases h'), fun _ => ?_⟩, by split_ifs <;> simp⟩
    have h1 : ¬ (t - ⌊t⌋₊ < 1 / 2) := by linarith
    have h2 : ¬ (1 / 2 < t - ⌊t⌋₊) := by linarith
    simp only [h1, h2, ↓reduceIte]; split_ifs with h3 <;> omega
  · have : ∀ h : 1 / 2 ≤ t - ⌊t⌋₊, ¬ (t - ⌊t⌋₊ < 1 / 2) := fun h => not_lt.mpr h
    refine ⟨fun h => by simp only [h, ↓reduceIte],
      fun h => by simp only [this h.le, ↓reduceIte],
      fun h => ⟨fun _ => by simp only [this h.ge, ↓reduceIte], (fun h' => by cases h')⟩,
      by split_ifs <;> simp⟩

/-- The nearest rounding of `t` is no farther from `t` than either neighbour. -/
theorem gridRound_nearest (hmode : mode = .rne ∨ mode = .rna) (s : Bool) {t : ℝ} (ht : 0 ≤ t) :
    |(gridRound mode s t : ℝ) - t| ≤ t - ⌊t⌋₊ ∧ |(gridRound mode s t : ℝ) - t| ≤ ⌈t⌉₊ - t := by
  obtain ⟨hlt, hgt, htie, -⟩ := gridRound_near hmode s t
  have hf1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have hf2 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  rcases eq_or_lt_of_le hf1 with heq | hlt'
  · -- `t` is an integer
    have hn := hlt (by rw [← heq]; norm_num)
    rw [hn, ← heq, Nat.ceil_natCast]; simp
  · have hc := ceil_eq_succ hlt'
    rw [hc]; push_cast
    rcases lt_trichotomy (t - ⌊t⌋₊) (1 / 2) with h | h | h
    · rw [hlt h]; constructor <;> rw [abs_le] <;> constructor <;> linarith
    · rcases (gridRound_near hmode s t).2.2.2 with hn | hn <;>
        · rw [hn]; push_cast; constructor <;> rw [abs_le] <;> constructor <;> linarith
    · rw [hgt h]; push_cast; constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem overflow_near (hmode : mode = .rne ∨ mode = .rna) (s : Bool) :
    overflow (e := e) (m := m) mode s = inf s := by
  rcases hmode with rfl | rfl <;> rfl


/-- A finite nearest result is `±n · 2^q`: nearest modes overflow only to infinity. -/
theorem nearest_toReal (he : 1 ≤ e) (hmode : mode = .rne ∨ mode = .rna) (hv : v ≠ 0)
    (hr : (roundReal (e := e) (m := m) mode v).isFinite = true) :
    (roundReal (e := e) (m := m) mode v).toReal = signR (decide (v < 0)) *
      (gridRound mode (decide (v < 0)) (|v| / 2 ^ ulpExp (e := e) (m := m) v) *
        2 ^ ulpExp (e := e) (m := m) v) := by
  obtain ⟨h1, h2⟩ := roundReal_encodes (e := e) (m := m) he mode hv
  rw [abs_signR_mul _ (mul_nonneg (Nat.cast_nonneg _) (two_zpow_pos _).le)] at h1 h2
  by_cases hB : (gridRound mode (decide (v < 0)) (|v| / 2 ^ ulpExp (e := e) (m := m) v) : ℝ) *
      2 ^ ulpExp (e := e) (m := m) v < 2 ^ (emax e + 1)
  · exact (h1 hB).2.2
  · rw [h2 (not_lt.mp hB), overflow_near hmode, isFinite_inf] at hr; cases hr

/-- **Rounding to nearest.** A finite result is at least as close to `v` as every finite
value. -/
theorem roundReal_nearest (he : 2 ≤ e) (hmode : mode = .rne ∨ mode = .rna) (hv : v ≠ 0)
    (hr : (roundReal (e := e) (m := m) mode v).isFinite = true)
    {x : IEEEFloat e m} (hx : x.isFinite = true) :
    |(roundReal (e := e) (m := m) mode v).toReal - v| ≤ |x.toReal - v| := by
  have hval := nearest_toReal (by omega) hmode hv hr
  have hgap := finite_gap he hv hx
  unfold gridBelow gridAbove at hgap
  have hnear := gridRound_nearest hmode (decide (v < 0)) (scaled_nonneg (v := v) (e := e) (m := m))
  have hp := two_zpow_pos (ulpExp (e := e) (m := m) v)
  have hva : |v| = |v| / 2 ^ ulpExp (e := e) (m := m) v * 2 ^ ulpExp (e := e) (m := m) v :=
    (div_mul_cancel₀ _ hp.ne').symm
  rw [abs_sub_eq (v := v) x.toReal, abs_sub_eq (v := v) (roundReal _ _).toReal, hval, ← mul_assoc,
    signR_mul_self, one_mul]
  generalize decide (v < 0) = s at *
  generalize |v| / 2 ^ ulpExp (e := e) (m := m) v = t at *
  generalize ulpExp (e := e) (m := m) v = q at *
  generalize gridRound mode s t = n at *
  generalize signR s * x.toReal = y at *
  generalize |v| = a at *
  subst hva
  have hd : |(n : ℝ) * 2 ^ q - t * 2 ^ q| = |(n : ℝ) - t| * 2 ^ q := by
    rw [← sub_mul, abs_mul, abs_of_pos hp]
  rw [hd]
  rcases hgap with h | h
  · calc |(n : ℝ) - t| * 2 ^ q ≤ (t - ⌊t⌋₊) * 2 ^ q := mul_le_mul_of_nonneg_right hnear.1 hp.le
      _ ≤ t * 2 ^ q - y := by linarith
      _ ≤ _ := by rw [abs_sub_comm]; exact le_abs_self _
  · calc |(n : ℝ) - t| * 2 ^ q ≤ (⌈t⌉₊ - t) * 2 ^ q := mul_le_mul_of_nonneg_right hnear.2 hp.le
      _ ≤ y - t * 2 ^ q := by linarith
      _ ≤ _ := le_abs_self _

/-- The midpoint between the largest finite magnitude and `2^(emax+1)`. -/
noncomputable def overflowThreshold : ℝ := (2 ^ (m + 1) - 1 / 2) * 2 ^ (emax e - m)

/-- The arithmetic of overflow for a nearest rounding: `n` quanta reach `2^(emax+1)` exactly
when `a` reaches the threshold. -/
private theorem nearest_overflow_arith (he : 2 ≤ e) (hmode : mode = .rne ∨ mode = .rna)
    (s : Bool) {a t : ℝ} {q L : ℤ}
    (hL1 : (2 : ℝ) ^ L ≤ a) (hL2 : a < 2 ^ (L + 1)) (hq : q = max (L - m) (qmin e m))
    (ha : a = t * 2 ^ q) (ht0 : 0 ≤ t) (htlt : t < 2 ^ (m + 1)) :
    2 ^ (emax e + 1) ≤ (gridRound mode s t : ℝ) * 2 ^ q ↔
      overflowThreshold (e := e) (m := m) ≤ a := by
  have hp := two_zpow_pos q
  have hbias : 1 ≤ bias e := by
    unfold bias
    have : 2 ≤ 2 ^ (e - 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hemin : emin e + 1 ≤ emax e := by unfold emin emax; omega
  have hΩ : overflowThreshold (e := e) (m := m) = 2 ^ (emax e + 1) - 2 ^ (emax e - m) / 2 := by
    unfold overflowThreshold; rw [sub_mul, natpow_zpow]; push_cast; ring_nf
  have hsmall : (2 : ℝ) ^ (emax e - m) / 2 < 2 ^ emax e := by
    have : (2 : ℝ) ^ (emax e - m) ≤ 2 ^ emax e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [two_zpow_pos (emax e)]
  have hB : (2 : ℝ) ^ (emax e + 1) = 2 * 2 ^ emax e := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  obtain ⟨hlt, hgt, htie, hn01⟩ := gridRound_near hmode s t
  set n := gridRound mode s t
  have hf1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have hf2 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have hnR : (n : ℝ) ≤ ⌊t⌋₊ + 1 := by rcases hn01 with h | h <;> rw [h] <;> push_cast <;> linarith
  -- in the top binade the quantum is `emax - m`
  have hqtop : L = emax e → q = emax e - m := by
    intro h; rw [hq, h]; unfold qmin; omega
  constructor
  · intro hN; by_contra hc; rw [not_le] at hc
    have hLe : L ≤ emax e := by
      have := lt_of_le_of_lt hL1 (by linarith [two_zpow_pos (emax e - m)] : a < 2 ^ (emax e + 1))
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this; omega
    rcases lt_or_eq_of_le hLe with hLt | hLq
    · -- a lower binade: `n ≤ 2^(m+1)` quanta of at most `2^(emax - 1 - m)`
      have hn : (n : ℝ) ≤ 2 ^ (m + 1) := by
        have : (⌊t⌋₊ : ℝ) + 1 ≤ 2 ^ (m + 1) := by
          have h' : ⌊t⌋₊ < 2 ^ (m + 1) := Nat.floor_lt ht0 |>.mpr (by exact_mod_cast htlt)
          have : ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast h'
          push_cast at this; exact this
        linarith
      have hq' : q ≤ emax e - 1 - m := by rw [hq]; unfold qmin; omega
      have : (n : ℝ) * 2 ^ q ≤ 2 ^ emax e :=
        calc (n : ℝ) * 2 ^ q ≤ 2 ^ (m + 1) * 2 ^ q := mul_le_mul_of_nonneg_right hn hp.le
          _ = 2 ^ (((m + 1 : ℕ) : ℤ) + q) := natpow_zpow _ _
          _ ≤ 2 ^ emax e := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
      linarith [two_zpow_pos (emax e)]
    · -- the top binade: `t < 2^(m+1) - 1/2`
      have hq' := hqtop hLq
      have hΩt : t < 2 ^ (m + 1) - 1 / 2 := by
        have : t * 2 ^ q < (2 ^ (m + 1) - 1 / 2) * 2 ^ q := by
          rw [← ha, hq']; unfold overflowThreshold at hc; exact hc
        exact lt_of_mul_lt_mul_right this hp.le
      rcases lt_or_ge (t - ⌊t⌋₊) (1 / 2) with h | h
      · rw [hlt h] at hN
        have : (⌊t⌋₊ : ℝ) * 2 ^ q ≤ a := by rw [ha]; exact mul_le_mul_of_nonneg_right hf1 hp.le
        linarith [two_zpow_pos (emax e - m)]
      · have hfl : (n : ℝ) ≤ 2 ^ (m + 1) - 1 := by
          have h' : ⌊t⌋₊ + 1 < 2 ^ (m + 1) := by
            have : ((⌊t⌋₊ + 1 : ℕ) : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          have : ((⌊t⌋₊ + 1 + 1 : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast h'
          push_cast at this; linarith
        have : (n : ℝ) * 2 ^ q ≤ maxReal (e := e) (m := m) := by
          unfold maxReal; rw [← hq']; exact mul_le_mul_of_nonneg_right hfl hp.le
        linarith [maxReal_lt (e := e) (m := m)]
  · intro hc
    have hvE : 2 ^ emax e < a := by linarith
    have hLe : emax e ≤ L := by
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_lt_of_le hvE hL2.le)
      omega
    rcases lt_or_eq_of_le hLe with hLt | hLq
    · -- above the top binade: at least `2^m` quanta of `2^(L - m)`
      have hq' : q = L - m := by rw [hq]; unfold qmin; omega
      have hge : (2 : ℝ) ^ m ≤ t := by
        have : (2 : ℝ) ^ m * 2 ^ q ≤ t * 2 ^ q := by
          rw [← ha, natpow_zpow, hq']; simpa using hL1
        exact le_of_mul_le_mul_right this hp
      have hfl : (2 : ℝ) ^ m ≤ ⌊t⌋₊ := by
        have := Nat.le_floor (n := 2 ^ m) (a := t) (by push_cast; exact hge); exact_mod_cast this
      have hn : (⌊t⌋₊ : ℝ) ≤ n := by
        rcases hn01 with h | h
        · rw [h]
        · rw [h]; push_cast; linarith
      calc (2 : ℝ) ^ (emax e + 1) ≤ 2 ^ L := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 2 ^ m * 2 ^ q := by rw [natpow_zpow, hq']; congr 1; ring
        _ ≤ n * 2 ^ q := mul_le_mul_of_nonneg_right (le_trans hfl hn) hp.le
    · -- the top binade: `⌊t⌋ = 2^(m+1) - 1` and the rounding goes up to `2^(m+1)`
      have hq' := hqtop hLq.symm
      have hΩt : 2 ^ (m + 1) - 1 / 2 ≤ t := by
        have : (2 ^ (m + 1) - 1 / 2) * 2 ^ q ≤ t * 2 ^ q := by
          rw [← ha, hq']; unfold overflowThreshold at hc; exact hc
        exact le_of_mul_le_mul_right this hp
      have hm1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hfeq : ⌊t⌋₊ = 2 ^ (m + 1) - 1 := by
        rw [Nat.floor_eq_iff ht0]; push_cast [hm1]; constructor <;> linarith
      have hhalf : 1 / 2 ≤ t - ⌊t⌋₊ := by rw [hfeq]; push_cast [hm1]; linarith
      have hup : n = ⌊t⌋₊ + 1 := by
        rcases lt_or_eq_of_le hhalf with h | h
        · exact hgt h
        · rcases hmode with rfl | rfl
          · have hev := (htie h.symm).2 rfl
            rcases hn01 with h' | h'
            · rw [h', hfeq] at hev
              have : (2 ^ (m + 1) - 1) % 2 = 1 := by rw [pow_succ]; omega
              omega
            · exact h'
          · exact (htie h.symm).1 rfl
      have hn : n = 2 ^ (m + 1) := by rw [hup, hfeq]; omega
      rw [hn, hq']; push_cast; rw [natpow_zpow]; apply le_of_eq; congr 1; push_cast; ring

/-- **Overflow when rounding to nearest.** The result is finite or `±∞`, and it is `±∞` exactly
when `|v|` reaches the midpoint between the largest finite magnitude and `2^(emax+1)`. -/
theorem roundReal_nearest_inf (he : 2 ≤ e) (hmode : mode = .rne ∨ mode = .rna) (hv : v ≠ 0) :
    ((roundReal (e := e) (m := m) mode v).isFinite = true ∨
      roundReal (e := e) (m := m) mode v = inf (decide (v < 0))) ∧
    (roundReal (e := e) (m := m) mode v = inf (decide (v < 0)) ↔
      overflowThreshold (e := e) (m := m) ≤ |v|) := by
  obtain ⟨h1, h2⟩ := roundReal_encodes (e := e) (m := m) (by omega) mode hv
  rw [abs_signR_mul _ (mul_nonneg (Nat.cast_nonneg _) (two_zpow_pos _).le)] at h1 h2
  have hinf : roundReal (e := e) (m := m) mode v = inf (decide (v < 0)) ↔
      2 ^ (emax e + 1) ≤ (gridRound mode (decide (v < 0)) (|v| / 2 ^ ulpExp (e := e) (m := m) v) : ℝ) *
        2 ^ ulpExp (e := e) (m := m) v := by
    constructor
    · intro h; by_contra hc
      have := (h1 (not_le.mp hc)).1; rw [h, isFinite_inf] at this; cases this
    · intro h; rw [h2 h, overflow_near hmode]
  refine ⟨?_, hinf.trans ?_⟩
  · by_cases hB : 2 ^ (emax e + 1) ≤ (gridRound mode (decide (v < 0))
        (|v| / 2 ^ ulpExp (e := e) (m := m) v) : ℝ) * 2 ^ ulpExp (e := e) (m := m) v
    · exact Or.inr (hinf.mpr hB)
    · exact Or.inl (h1 (not_le.mp hB)).1
  obtain ⟨hL1, hL2⟩ := log_bounds hv
  exact nearest_overflow_arith he hmode _ hL1 hL2 rfl
    (div_mul_cancel₀ _ (two_zpow_pos _).ne').symm scaled_nonneg (scaled_lt hv)

/-- The arithmetic of a tie: if `y`, off the grid strictly between the neighbours of `a`, is as
close to `a` as the rounding, then `a` is a midpoint and `y` is the other neighbour. -/
private theorem tie_half {a t y : ℝ} {q : ℤ} {n : ℕ} (ha : a = t * 2 ^ q) (ht0 : 0 ≤ t)
    (hn : n = ⌊t⌋₊ ∨ n = ⌈t⌉₊)
    (hgap : y ≤ ⌊t⌋₊ * 2 ^ q ∨ ⌈t⌉₊ * 2 ^ q ≤ y)
    (hnear : |(n : ℝ) - t| ≤ t - ⌊t⌋₊ ∧ |(n : ℝ) - t| ≤ ⌈t⌉₊ - t)
    (htie : |y - a| = |n * 2 ^ q - a|) (hne : y ≠ n * 2 ^ q) :
    t - ⌊t⌋₊ = 1 / 2 ∧ (n = ⌊t⌋₊ + 1 ∧ y = ⌊t⌋₊ * 2 ^ q ∨ n = ⌊t⌋₊ ∧ y = (⌊t⌋₊ + 1) * 2 ^ q) := by
  have hp := two_zpow_pos q
  have hf1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have hf2 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have hc1 : t ≤ ⌈t⌉₊ := Nat.le_ceil t
  have hcf : ⌈t⌉₊ ≤ ⌊t⌋₊ + 1 := Nat.ceil_le_floor_add_one t
  have hfc : ⌊t⌋₊ ≤ ⌈t⌉₊ := Nat.floor_le_ceil t
  have hd : |(n : ℝ) * 2 ^ q - a| = |(n : ℝ) - t| * 2 ^ q := by
    rw [ha, ← sub_mul, abs_mul, abs_of_pos hp]
  rw [hd] at htie
  subst ha
  -- the rounding is the other neighbour, one quantum away
  have hother : ∀ {k : ℕ}, y = k * 2 ^ q → n ≠ k := fun hy hk => hne (by rw [hy, hk])
  rcases hgap with h | h
  · -- `y` is at or below the lower neighbour, as close as the rounding: it is that neighbour
    have hy : |y - t * 2 ^ q| = t * 2 ^ q - y := by
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    rw [hy] at htie
    have h1 := mul_le_mul_of_nonneg_right hnear.1 hp.le
    have hyeq : y = ⌊t⌋₊ * 2 ^ q := by nlinarith
    have hnc : n = ⌈t⌉₊ := hn.resolve_left (hother hyeq)
    have hc : n = ⌊t⌋₊ + 1 := by have := hother hyeq; omega
    have hnR : (n : ℝ) = ⌊t⌋₊ + 1 := by rw [hc]; push_cast; ring
    have hdist : |(n : ℝ) - t| * 2 ^ q = (t - ⌊t⌋₊) * 2 ^ q := by rw [← htie, hyeq]; ring
    rw [hnR, abs_of_nonneg (by linarith)] at hdist
    have := mul_right_cancel₀ hp.ne' hdist
    exact ⟨by linarith, Or.inl ⟨hc, hyeq⟩⟩
  · -- symmetric: `y` is the upper neighbour
    have hy : |y - t * 2 ^ q| = y - t * 2 ^ q := abs_of_nonneg (by nlinarith)
    rw [hy] at htie
    have h1 := mul_le_mul_of_nonneg_right hnear.2 hp.le
    have hyeq : y = ⌈t⌉₊ * 2 ^ q := by nlinarith
    have hnf : n = ⌊t⌋₊ := hn.resolve_right (hother hyeq)
    have hc : ⌈t⌉₊ = ⌊t⌋₊ + 1 := by have := hother hyeq; omega
    have hcR : (⌈t⌉₊ : ℝ) = ⌊t⌋₊ + 1 := by rw [hc]; push_cast; ring
    have hdist : |(n : ℝ) - t| * 2 ^ q = (⌈t⌉₊ - t) * 2 ^ q := by rw [← htie, hyeq]; ring
    rw [hnf, abs_sub_comm, abs_of_nonneg (by linarith), hcR] at hdist
    have := mul_right_cancel₀ hp.ne' hdist
    rw [hcR] at hyeq
    exact ⟨by linarith, Or.inr ⟨hnf, hyeq⟩⟩

/-- A tie, seen from the side of `v`: the result `n` quanta, and the other value `y`. -/
private theorem nearest_tie (he : 2 ≤ e) (hmode : mode = .rne ∨ mode = .rna) (hv : v ≠ 0)
    (hr : (roundReal (e := e) (m := m) mode v).isFinite = true)
    {x : IEEEFloat e m} (hx : x.isFinite = true)
    (htie : |x.toReal - v| = |(roundReal (e := e) (m := m) mode v).toReal - v|)
    (hne : x.toReal ≠ (roundReal (e := e) (m := m) mode v).toReal) :
    let t := |v| / 2 ^ ulpExp (e := e) (m := m) v
    let n := gridRound mode (decide (v < 0)) t
    t - ⌊t⌋₊ = 1 / 2 ∧
      (n = ⌊t⌋₊ + 1 ∧ signR (decide (v < 0)) * x.toReal = ⌊t⌋₊ * 2 ^ ulpExp (e := e) (m := m) v ∨
       n = ⌊t⌋₊ ∧ signR (decide (v < 0)) * x.toReal =
        (⌊t⌋₊ + 1) * 2 ^ ulpExp (e := e) (m := m) v) := by
  intro t n
  have hval := nearest_toReal (by omega) hmode hv hr
  have hgap := finite_gap he hv hx
  unfold gridBelow gridAbove at hgap
  have hnear := gridRound_nearest hmode (decide (v < 0)) (scaled_nonneg (v := v) (e := e) (m := m))
  have hcases := gridRound_cases mode (decide (v < 0)) (|v| / 2 ^ ulpExp (e := e) (m := m) v)
  rw [abs_sub_eq (v := v) x.toReal, abs_sub_eq (v := v) (roundReal _ _).toReal, hval, ← mul_assoc,
    signR_mul_self, one_mul] at htie
  have hne' : signR (decide (v < 0)) * x.toReal ≠ n * 2 ^ ulpExp (e := e) (m := m) v := by
    intro h; apply hne
    rw [hval, ← h, ← mul_assoc, signR_mul_self, one_mul]
  exact tie_half (div_mul_cancel₀ _ (two_zpow_pos _).ne').symm scaled_nonneg hcases hgap hnear
    htie hne'

/-- **Ties, `rne`.** When another finite value is exactly as close to `v`, the result is an even
multiple of the quantum. -/
theorem roundReal_rne_tie (he : 2 ≤ e) (hv : v ≠ 0)
    (hr : (roundReal (e := e) (m := m) .rne v).isFinite = true)
    {x : IEEEFloat e m} (hx : x.isFinite = true)
    (htie : |x.toReal - v| = |(roundReal (e := e) (m := m) .rne v).toReal - v|)
    (hne : x.toReal ≠ (roundReal (e := e) (m := m) .rne v).toReal) :
    ∃ j : ℕ, |(roundReal (e := e) (m := m) .rne v).toReal| =
      2 * j * 2 ^ ulpExp (e := e) (m := m) v := by
  obtain ⟨hhalf, -⟩ := nearest_tie he (Or.inl rfl) hv hr hx htie hne
  have hev := ((gridRound_near (Or.inl rfl) (decide (v < 0)) _).2.2.1 hhalf).2 rfl
  refine ⟨gridRound .rne (decide (v < 0)) (|v| / 2 ^ ulpExp (e := e) (m := m) v) / 2, ?_⟩
  rw [nearest_toReal (by omega) (Or.inl rfl) hv hr,
    abs_signR_mul _ (mul_nonneg (Nat.cast_nonneg _) (two_zpow_pos _).le)]
  congr 1
  have : 2 * (gridRound .rne (decide (v < 0)) (|v| / 2 ^ ulpExp (e := e) (m := m) v) / 2) =
    gridRound .rne (decide (v < 0)) (|v| / 2 ^ ulpExp (e := e) (m := m) v) := by omega
  exact_mod_cast this.symm

/-- **Ties, `rna`.** When another finite value is exactly as close to `v`, the result has the
larger magnitude. -/
theorem roundReal_rna_tie (he : 2 ≤ e) (hv : v ≠ 0)
    (hr : (roundReal (e := e) (m := m) .rna v).isFinite = true)
    {x : IEEEFloat e m} (hx : x.isFinite = true)
    (htie : |x.toReal - v| = |(roundReal (e := e) (m := m) .rna v).toReal - v|)
    (hne : x.toReal ≠ (roundReal (e := e) (m := m) .rna v).toReal) :
    |x.toReal| < |(roundReal (e := e) (m := m) .rna v).toReal| := by
  obtain ⟨hhalf, hcase⟩ := nearest_tie he (Or.inr rfl) hv hr hx htie hne
  have hup := ((gridRound_near (Or.inr rfl) (decide (v < 0)) _).2.2.1 hhalf).1 rfl
  have hp := two_zpow_pos (ulpExp (e := e) (m := m) v)
  rw [nearest_toReal (by omega) (Or.inr rfl) hv hr,
    abs_signR_mul _ (mul_nonneg (Nat.cast_nonneg _) hp.le)]
  have hx' : |x.toReal| = |signR (decide (v < 0)) * x.toReal| := by
    rw [abs_mul, abs_signR, one_mul]
  rcases hcase with ⟨-, hy⟩ | ⟨hn, -⟩
  · rw [hx', hy, hup, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.le)]; push_cast
    exact mul_lt_mul_of_pos_right (by linarith) hp
  · rw [hup] at hn; omega

end nearest

end IEEEFloat

end Aeneas.Std.IEEE
