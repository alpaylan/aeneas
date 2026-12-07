module
public import Aeneas.Std.Float.Spec.Grid
public import Aeneas.Std.Float.IEEE.Decode
@[expose] public section

/-!
# What bit patterns and exact results mean, as real numbers

- `IEEEFloat.toReal`: the value of a finite bit pattern (`decode`, read as a real).
- `Ext.Denotes r v`: the exact or located result `r` of an operation stands for the real `v`.
  A located result is a real known only up to its `Loc` within a unit of its exponent.
-/

namespace Aeneas.Std.IEEE

/-- `±1` for a sign bit. -/
def signR (s : Bool) : ℝ := if s then -1 else 1

namespace Located

/-- The located value `x` stands for `v`: same sign, and `|v|` is located by `x` on the grid
`2^x.ex`. -/
def Denotes (x : Located) (v : ℝ) : Prop :=
  v ≠ 0 ∧ x.sign = decide (v < 0) ∧ 0 < x.mant ∧ x.loc.Locates x.mant (|v| / 2 ^ x.ex)

/-- The value of an exact located value. -/
noncomputable def toReal (x : Located) : ℝ := signR x.sign * x.mant * 2 ^ x.ex

end Located

/-- The finite real result an `Ext` stands for (`nan` and infinities stand for none). -/
def Ext.Denotes : Ext → ℝ → Prop
  | .zero _, v => v = 0
  | .num x,  v => x.Denotes v
  | _, _ => False

namespace IEEEFloat

variable {e m : Nat}

/-- The value of a finite bit pattern (`0` for infinities and NaNs). -/
noncomputable def toReal (x : IEEEFloat e m) : ℝ :=
  match x.decode with
  | .num l => l.toReal
  | _ => 0

end IEEEFloat

theorem signR_mul_abs {v : ℝ} : signR (decide (v < 0)) * |v| = v := by
  unfold signR; by_cases h : v < 0 <;> simp [h, abs_of_neg, abs_of_nonneg, not_lt.mp]

/-- An exact located value denotes its value. -/
theorem Located.denotes_toReal {x : Located} (hx : x.loc = .exact) (hm : 0 < x.mant) :
    x.Denotes x.toReal := by
  have hp : (0 : ℝ) < 2 ^ x.ex := zpow_pos (by norm_num) _
  have hmR : (0 : ℝ) < x.mant := by exact_mod_cast hm
  unfold Denotes toReal signR
  rw [hx]
  cases hs : x.sign <;> simp only [Loc.Locates, Bool.false_eq_true, reduceIte, one_mul, neg_mul]
  · refine ⟨by positivity, by simp; positivity, hm, ?_⟩
    rw [abs_of_pos (by positivity)]; field_simp
  · refine ⟨by simp; constructor <;> positivity, by simp; positivity, hm, ?_⟩
    rw [abs_neg, abs_of_pos (by positivity)]; field_simp

end Aeneas.Std.IEEE
