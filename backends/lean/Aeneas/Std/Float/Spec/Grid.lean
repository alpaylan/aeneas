module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Aeneas.Std.Float.IEEE.Round
@[expose] public section

/-!
# Rounding to a grid: the meaning of `Loc`, `shiftLoc`, `roundsUp` and `roundAt`

Everything here is about one nonnegative real `t` measured in units of the grid: `Loc.Locates loc n t`
says where `t` lies relative to the integer `n`, and `gridRound mode sign t` is the integer that
`t` rounds to in a mode (for a value of sign `sign`; only the directed modes look at it). The main
result, `roundAt_eq`, says that `roundAt` computes `gridRound` of the located value.
-/

namespace Aeneas.Std.IEEE

open scoped Classical

/-- Where `t` lies relative to the integer `n`: on it, or in the lower half, at the middle, or in
the upper half of the open interval `(n, n + 1)`. -/
def Loc.Locates : Loc → ℕ → ℝ → Prop
  | .exact, n, t => t = n
  | .below, n, t => n < t ∧ t < n + 1 / 2
  | .half,  n, t => t = n + 1 / 2
  | .above, n, t => n + 1 / 2 < t ∧ t < n + 1

/-- The integer a nonnegative `t` rounds to. `sign` is the sign of the value `t` measures. -/
noncomputable def gridRound (mode : Mode) (sign : Bool) (t : ℝ) : ℕ :=
  let f := ⌊t⌋₊
  let c := ⌈t⌉₊
  match mode with
  | .rtz => f
  | .rup => if sign then f else c
  | .rdn => if sign then c else f
  | .rna => if t - f < 1 / 2 then f else f + 1
  | .rne => if t - f < 1 / 2 then f else if 1 / 2 < t - f then f + 1 else if f % 2 = 0 then f else f + 1

namespace Loc

theorem Locates.floor {loc : Loc} {n : ℕ} {t : ℝ} (h : loc.Locates n t) : ⌊t⌋₊ = n := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Nat.floor_eq_iff (by cases loc <;> simp only [Locates] at h <;> linarith)]
  cases loc <;> simp only [Locates] at h <;> constructor <;> linarith

theorem Locates.nonneg {loc : Loc} {n : ℕ} {t : ℝ} (h : loc.Locates n t) : 0 ≤ t := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  cases loc <;> simp only [Locates] at h <;> linarith

/-- `ceil` of a located value: `n` when exact, otherwise `n + 1`. -/
theorem Locates.ceil {loc : Loc} {n : ℕ} {t : ℝ} (h : loc.Locates n t) :
    ⌈t⌉₊ = if loc = .exact then n else n + 1 := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  cases loc <;> simp only [Locates] at h <;> simp
  · rw [h]; simp
  all_goals
    rw [Nat.ceil_eq_iff (by omega)]; push_cast; constructor <;> linarith

end Loc

/-- `roundsUp` decides `gridRound`: rounding a located `t` gives `n` or `n + 1` as it says. -/
theorem roundsUp_eq {loc : Loc} {n : ℕ} {t : ℝ} (h : loc.Locates n t) (mode : Mode) (sign : Bool) :
    (if roundsUp mode sign n loc then n + 1 else n) = gridRound mode sign t := by
  have hf := h.floor
  have hc := h.ceil
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold gridRound
  simp only [hf, hc]
  cases mode <;> cases loc <;> cases sign <;> simp only [Loc.Locates] at h <;>
    simp only [roundsUp, reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      reduceCtorEq]
  all_goals split_ifs
  all_goals first | rfl | omega | (exfalso; linarith) | simp_all

/-- Scaling a located value: `t` measured on a grid `2^k` times coarser. -/
theorem Loc.Locates.scale {loc : Loc} {n : ℕ} {t R : ℝ} (hR : 0 < R) :
    loc.Locates n (t / R) ↔
      match loc with
      | .exact => t = n * R
      | .below => n * R < t ∧ t < n * R + R / 2
      | .half  => t = n * R + R / 2
      | .above => n * R + R / 2 < t ∧ t < n * R + R := by
  cases loc <;> simp only [Locates]
  · rw [div_eq_iff hR.ne']
  · rw [lt_div_iff₀ hR, div_lt_iff₀ hR]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · rw [div_eq_iff hR.ne']; constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ hR, div_lt_iff₀ hR]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- **`shiftLoc` is correct**: dividing a located value by `2^k` locates the quotient. -/
theorem shiftLoc_locates {loc : Loc} {n : ℕ} {t : ℝ} (h : loc.Locates n t) (k : ℕ) :
    (shiftLoc n k loc).2.Locates (shiftLoc n k loc).1 (t / 2 ^ k) := by
  unfold shiftLoc
  by_cases hk : k = 0
  · subst hk; simpa using h
  simp only [hk, reduceIte]
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hdm : n >>> k * 2 ^ k + n % 2 ^ k = n := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm]; exact Nat.div_add_mod n (2 ^ k)
  have hr : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  -- everything in ℝ
  have hdmR : ((n >>> k : ℕ) : ℝ) * 2 ^ k + ((n % 2 ^ k : ℕ) : ℝ) = n := by exact_mod_cast hdm
  have hrR : ((n % 2 ^ k : ℕ) : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast hr
  have h2R : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by exact_mod_cast h2
  generalize n >>> k = q at hdmR
  generalize hrdef : n % 2 ^ k = r at hrR hdmR
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hH : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
  rcases (show r = 0 ∨ (0 < r ∧ r < 2 ^ (k - 1)) ∨ r = 2 ^ (k - 1) ∨ 2 ^ (k - 1) < r by omega)
    with c | ⟨c0, c⟩ | c | c
  · -- the dropped bits are zero: exact stays exact, anything else is just above the grid point
    subst c
    have hq : (q : ℝ) * 2 ^ k = n := by simpa using hdmR
    cases loc <;> simp only [reduceIte, reduceCtorEq] <;>
      rw [Loc.Locates.scale hpos] <;> simp only <;> simp only [Loc.Locates] at h
    all_goals first | linarith | (constructor <;> linarith)
  · have c0R : (1 : ℝ) ≤ r := by exact_mod_cast c0
    have cR : (r : ℝ) + 1 ≤ 2 ^ (k - 1) := by exact_mod_cast c
    simp only [c0.ne', c, reduceIte]
    rw [Loc.Locates.scale hpos]; simp only
    cases loc <;> simp only [Loc.Locates] at h
    all_goals first | linarith | (constructor <;> linarith)
  · have cR : (r : ℝ) = 2 ^ (k - 1) := by subst c; push_cast; ring
    simp only [c, lt_irrefl, reduceIte, Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)]
    cases loc <;> simp only [reduceIte, reduceCtorEq] <;>
      rw [Loc.Locates.scale hpos] <;> simp only <;> simp only [Loc.Locates] at h
    all_goals first | linarith | (constructor <;> linarith)
  · have cR : 2 ^ (k - 1) + 1 ≤ (r : ℝ) := by exact_mod_cast c
    have c0 : r ≠ 0 := by omega
    simp only [c0, c.ne', not_lt.mpr c.le, reduceIte]
    rw [Loc.Locates.scale hpos]; simp only
    cases loc <;> simp only [Loc.Locates] at h
    all_goals first | linarith | (constructor <;> linarith)

/-- A grid point rounds to itself in every mode. -/
theorem gridRound_natCast (mode : Mode) (sign : Bool) (n : ℕ) : gridRound mode sign n = n := by
  have h : Loc.exact.Locates n (n : ℝ) := rfl
  rw [← roundsUp_eq h]; simp [roundsUp]

/-- **`roundAt` is correct**: it rounds the located value to the grid `2^q`. The precondition is
that of `roundAt`: the value is not finer than the grid, or it is exact. -/
theorem roundAt_eq (mode : Mode) (q : ℤ) (x : Located) {v : ℝ}
    (hx : x.loc.Locates x.mant (v / 2 ^ x.ex)) (hq : x.ex ≤ q ∨ x.loc = .exact) :
    roundAt mode q x = gridRound mode x.sign (v / 2 ^ q) := by
  unfold roundAt
  by_cases h : x.ex ≤ q
  · simp only [h, reduceIte]
    have hk : (2 : ℝ) ^ q = 2 ^ x.ex * 2 ^ (q - x.ex).toNat := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
    have hs := shiftLoc_locates hx (q - x.ex).toNat
    rw [div_div, ← hk] at hs
    exact roundsUp_eq hs mode x.sign
  · simp only [h, reduceIte]
    have he : x.loc = .exact := hq.resolve_left h
    rw [he] at hx
    simp only [Loc.Locates] at hx
    have hk : (2 : ℝ) ^ x.ex = 2 ^ q * 2 ^ (x.ex - q).toNat := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
    have hv : v / 2 ^ q = ((x.mant <<< (x.ex - q).toNat : ℕ) : ℝ) := by
      rw [Nat.shiftLeft_eq]; push_cast
      rw [← hx, hk]; field_simp
    rw [hv, gridRound_natCast]

end Aeneas.Std.IEEE
