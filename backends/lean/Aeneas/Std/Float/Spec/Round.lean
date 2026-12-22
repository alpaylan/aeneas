module
public import Aeneas.Std.Float.Spec.Value
public import Mathlib.Data.Int.Log
@[expose] public section

/-!
# Rounding a real number into a format

`roundReal mode v` is the rounding of a nonzero real `v` defined with real-number operations:
the quantum is chosen from `⌊log₂ |v|⌋` (`Int.log`), `|v|` is rounded to that grid with
`gridRound`, and the result is encoded. `roundLocated_eq` shows that the core's integer
computation (`roundLocated`, on located values) is exactly this.
-/

namespace Aeneas.Std.IEEE

namespace IEEEFloat

variable {e m : Nat}

/-- The rounding of a nonzero real into the format, in real arithmetic. -/
noncomputable def roundReal (mode : Mode) (v : ℝ) : IEEEFloat e m :=
  let s := decide (v < 0)
  let q := quantum (e := e) (m := m) (Int.log 2 |v|)
  encode mode s (gridRound mode s (|v| / 2 ^ q)) q

/-- The exponent of the leading bit of a located value is that of the value it locates. -/
theorem lead_eq {x : Located} {v : ℝ} (hx : x.Denotes v) :
    ((log2 x.mant : ℕ) : ℤ) + x.ex = Int.log 2 |v| := by
  obtain ⟨hv, -, hm, hl⟩ := hx
  have hp : (0 : ℝ) < 2 ^ x.ex := zpow_pos (by norm_num) _
  have hav : 0 < |v| := abs_pos.mpr hv
  rw [log2_eq]
  set L := Nat.log2 x.mant
  have hL1 : 2 ^ L ≤ x.mant := (Nat.le_log2 hm.ne').mp le_rfl
  have hL2 : x.mant < 2 ^ (L + 1) := (Nat.log2_lt hm.ne').mp (Nat.lt_succ_self _)
  have hL1R : (2 : ℝ) ^ L ≤ x.mant := by exact_mod_cast hL1
  have hL2R : (x.mant : ℝ) + 1 ≤ 2 ^ (L + 1) := by exact_mod_cast hL2
  -- `|v| / 2^ex` lies in `[mant, mant + 1)`
  have ht1 : (x.mant : ℝ) ≤ |v| / 2 ^ x.ex := by
    have := hl.floor; rw [← this]; exact Nat.floor_le (by positivity)
  have ht2 : |v| / 2 ^ x.ex < x.mant + 1 := by
    have := hl.floor; rw [← this]; exact Nat.lt_floor_add_one _
  have hz : (2 : ℝ) ^ ((L : ℤ) + x.ex) = 2 ^ L * 2 ^ x.ex := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]
  have hz1 : (2 : ℝ) ^ ((L : ℤ) + x.ex + 1) = 2 ^ (L + 1) * 2 ^ x.ex := by
    rw [show (L : ℤ) + x.ex + 1 = ((L + 1 : ℕ) : ℤ) + x.ex by push_cast; ring,
      zpow_add₀ (by norm_num), zpow_natCast]
  apply le_antisymm
  · rw [← Int.zpow_le_iff_le_log (by norm_num) hav]
    push_cast; rw [hz]
    rw [le_div_iff₀ hp] at ht1; nlinarith [mul_le_mul_of_nonneg_right hL1R hp.le]
  · rw [← Int.lt_add_one_iff, ← Int.lt_zpow_iff_log_lt (by norm_num) hav]
    push_cast; rw [hz1]
    rw [div_lt_iff₀ hp] at ht2; nlinarith

/-- **The core's rounding is `roundReal`.** For a located value with enough guard bits, the
integer computation of `roundLocated` gives the rounding of the real it stands for. -/
theorem roundLocated_eq (mode : Mode) {x : Located} {v : ℝ} (hx : x.Denotes v)
    (hg : x.Guarded (m + 1)) : roundLocated (e := e) (m := m) mode x = roundReal mode v := by
  unfold roundLocated roundReal
  have hlead := lead_eq hx
  obtain ⟨-, hs, hm, hl⟩ := hx
  rw [hlead, ← hs]
  dsimp only
  rw [roundAt_eq mode _ x hl]
  rcases hg with h | h
  · exact Or.inr h
  · left
    have hL : m + 2 ≤ log2 x.mant := by
      rw [log2_eq]; exact (Nat.le_log2 hm.ne').mpr (by simpa [pow_succ] using h)
    unfold quantum; rw [← hlead]; omega

end IEEEFloat

end Aeneas.Std.IEEE
