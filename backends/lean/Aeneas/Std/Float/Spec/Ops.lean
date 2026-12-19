module
public import Aeneas.Std.Float.Spec.DivSqrt
public import Aeneas.Std.Float.IEEE.Arith
public import Aeneas.Std.Float.IEEE.Convert
@[expose] public section

/-!
# Every operation is the rounding of its real result

For finite operands with a nonzero real result `v`, each operation of the core is
`roundReal mode v`:

| operation | real result |
|---|---|
| `add`, `sub`, `mul`, `div` | `x + y`, `x - y`, `x * y`, `x / y` |
| `fma` | `x * y + z` |
| `sqrt` | `√x` |
| `fmod` | `sign x · (|x| - ⌊|x| / |y|⌋ · |y|)` |
| `convert` | `x` (into the target format) |
| `ofInt` | `z` |
| `roundToIntegral` | `sign x · gridRound mode (sign x) |x|` |

and `toInt mode x` is `sign x · gridRound mode (sign x) |x|` exactly.
-/

namespace Aeneas.Std.IEEE

namespace IEEEFloat

variable {e m : Nat}

/-- A finite pattern decodes to an exact value that stands for `toReal`. -/
theorem decode_exact {x : IEEEFloat e m} (h : x.isFinite = true) :
    x.decode.IsExact ∧ x.decode.toReal = x.toReal := by
  refine ⟨?_, by unfold toReal Ext.toReal; cases x.decode <;> rfl⟩
  unfold isFinite at h
  unfold decode
  have h1 : ¬ x.biasedExp = expSpecial e := by simpa using h
  simp only [h1, reduceIte]
  split
  · split
    · trivial
    · next h2 => exact ⟨rfl, Nat.pos_of_ne_zero h2⟩
  · exact ⟨rfl, Nat.add_pos_left (Nat.two_pow_pos m) _⟩

/-- `round` of an exact nonzero value is `roundReal` of its value. -/
theorem round_exact (mode : Mode) {r : Ext} (hr : r.IsExact) (h0 : r.toReal ≠ 0) :
    round (e := e) (m := m) mode r = roundReal mode r.toReal := by
  cases r with
  | num l => exact roundLocated_eq mode (Ext.IsExact.denotes hr) (Or.inl hr.1)
  | zero s => simp [Ext.toReal] at h0
  | _ => exact hr.elim

/-- `round` of a located value is `roundReal` of the real it stands for. -/
theorem round_located (mode : Mode) {l : Located} {v : ℝ} (hl : l.Denotes v)
    (hg : l.Guarded (m + 1)) : round (e := e) (m := m) mode (.num l) = roundReal mode v :=
  roundLocated_eq mode hl hg

theorem neg_exact {r : Ext} (h : r.IsExact) : r.neg.IsExact ∧ r.neg.toReal = -r.toReal := by
  cases r <;> simp only [Ext.IsExact] at h <;> simp [Ext.neg, Ext.IsExact, Ext.toReal, h]
  rename_i x
  simp [Located.toReal, signR]; cases x.sign <;> simp

variable {x y z : IEEEFloat e m}

theorem add_eq (mode : Mode) (hx : x.isFinite) (hy : y.isFinite) (h0 : x.toReal + y.toReal ≠ 0) :
    add mode x y = roundReal mode (x.toReal + y.toReal) := by
  obtain ⟨hX, vX⟩ := decode_exact hx; obtain ⟨hY, vY⟩ := decode_exact hy
  obtain ⟨hA, vA⟩ := Ext.add_exact mode hX hY
  unfold add; rw [round_exact mode hA (by rw [vA, vX, vY]; exact h0), vA, vX, vY]

theorem sub_eq (mode : Mode) (hx : x.isFinite) (hy : y.isFinite) (h0 : x.toReal - y.toReal ≠ 0) :
    sub mode x y = roundReal mode (x.toReal - y.toReal) := by
  obtain ⟨hX, vX⟩ := decode_exact hx; obtain ⟨hY, vY⟩ := decode_exact hy
  obtain ⟨hN, vN⟩ := neg_exact hY
  obtain ⟨hA, vA⟩ := Ext.add_exact mode hX hN
  have hv : (Ext.add mode x.decode y.decode.neg).toReal = x.toReal - y.toReal := by
    rw [vA, vN, vX, vY]; ring
  unfold sub; rw [round_exact mode hA (by rw [hv]; exact h0), hv]

theorem mul_eq (mode : Mode) (hx : x.isFinite) (hy : y.isFinite) (h0 : x.toReal * y.toReal ≠ 0) :
    mul mode x y = roundReal mode (x.toReal * y.toReal) := by
  obtain ⟨hX, vX⟩ := decode_exact hx; obtain ⟨hY, vY⟩ := decode_exact hy
  obtain ⟨hA, vA⟩ := Ext.mul_exact hX hY
  unfold mul; rw [round_exact mode hA (by rw [vA, vX, vY]; exact h0), vA, vX, vY]

theorem fma_eq (mode : Mode) (hx : x.isFinite) (hy : y.isFinite) (hz : z.isFinite)
    (h0 : x.toReal * y.toReal + z.toReal ≠ 0) :
    fma mode x y z = roundReal mode (x.toReal * y.toReal + z.toReal) := by
  obtain ⟨hX, vX⟩ := decode_exact hx; obtain ⟨hY, vY⟩ := decode_exact hy
  obtain ⟨hZ, vZ⟩ := decode_exact hz
  obtain ⟨hA, vA⟩ := Ext.fma_exact mode hX hY hZ
  unfold fma; rw [round_exact mode hA (by rw [vA, vX, vY, vZ]; exact h0), vA, vX, vY, vZ]

/-- A finite pattern with a nonzero value decodes to an exact number. -/
theorem decode_num {x : IEEEFloat e m} (hx : x.isFinite) (h0 : x.toReal ≠ 0) :
    ∃ l, x.decode = .num l ∧ (Ext.num l).IsExact := by
  obtain ⟨hX, vX⟩ := decode_exact hx
  revert hX vX
  cases x.decode <;> intro hX vX <;> simp_all [Ext.IsExact, Ext.toReal]

theorem div_eq (mode : Mode) (hx : x.isFinite) (hy : y.isFinite) (h0 : x.toReal / y.toReal ≠ 0) :
    div mode x y = roundReal mode (x.toReal / y.toReal) := by
  have hx0 : x.toReal ≠ 0 := fun h => h0 (by rw [h, zero_div])
  have hy0 : y.toReal ≠ 0 := fun h => h0 (by rw [h, div_zero])
  obtain ⟨lx, hlx, hX⟩ := decode_num hx hx0
  obtain ⟨ly, hly, hY⟩ := decode_num hy hy0
  obtain ⟨l, hl, hd, hg⟩ := Ext.div_denotes (m + 1) hX hY
  have vX := (decode_exact hx).2; have vY := (decode_exact hy).2
  rw [hlx] at vX; rw [hly] at vY
  unfold div; rw [hlx, hly, hl, round_located mode (by rwa [vX, vY] at hd) hg]

theorem sqrt_eq (mode : Mode) (hx : x.isFinite) (h0 : 0 < x.toReal) :
    sqrt mode x = roundReal mode (Real.sqrt x.toReal) := by
  obtain ⟨lx, hlx, hX⟩ := decode_num hx h0.ne'
  have vX := (decode_exact hx).2; rw [hlx] at vX
  have hs : lx.sign = false := by
    rw [Ext.toReal_num] at vX
    by_contra hc; simp only [Bool.not_eq_false] at hc
    rw [hc] at vX; simp only [signR, reduceIte] at vX
    have : (0 : ℝ) ≤ lx.mant * 2 ^ lx.ex := by
      have := zpow_pos (by norm_num : (0 : ℝ) < 2) lx.ex; positivity
    linarith
  obtain ⟨l, hl, hd, hg⟩ := Ext.sqrt_denotes (m + 1) hX hs
  unfold sqrt; rw [hlx, hl, round_located mode (by rwa [vX] at hd) hg]

theorem fmod_eq (hx : x.isFinite) (hy : y.isFinite) (hx0 : x.toReal ≠ 0) (hy0 : y.toReal ≠ 0)
    (h0 : signR (decide (x.toReal < 0)) * (|x.toReal| - ⌊|x.toReal| / |y.toReal|⌋₊ * |y.toReal|) ≠ 0) :
    fmod x y = roundReal .rne
      (signR (decide (x.toReal < 0)) * (|x.toReal| - ⌊|x.toReal| / |y.toReal|⌋₊ * |y.toReal|)) := by
  obtain ⟨lx, hlx, hX⟩ := decode_num hx hx0
  obtain ⟨ly, hly, hY⟩ := decode_num hy hy0
  have vX := (decode_exact hx).2; have vY := (decode_exact hy).2
  rw [hlx] at vX; rw [hly] at vY
  obtain ⟨hF, vF⟩ := Ext.fmod_exact (x := lx) hY
  have hsx : lx.sign = decide (x.toReal < 0) := by
    have := (hX.denotes).2.1; rwa [vX] at this
  rw [vX, vY, hsx] at vF
  unfold fmod; rw [hlx, hly, round_exact .rne hF (by rw [vF]; exact h0), vF]

theorem convert_eq {e' m' : Nat} (mode : Mode) (hx : x.isFinite) (h0 : x.toReal ≠ 0) :
    convert (e' := e') (m' := m') mode x = roundReal mode x.toReal := by
  obtain ⟨hX, vX⟩ := decode_exact hx
  unfold convert; rw [round_exact mode hX (by rw [vX]; exact h0), vX]

theorem ofInt_eq (mode : Mode) {n : ℤ} (h0 : n ≠ 0) :
    ofInt (e := e) (m := m) mode n = roundReal mode n := by
  obtain ⟨hI, vI⟩ := Ext.ofInt_exact n
  unfold ofInt; rw [round_exact mode hI (by rw [vI]; exact_mod_cast h0), vI]

theorem gridRound_zero (mode : Mode) (s : Bool) : gridRound mode s 0 = 0 := by
  simpa using gridRound_natCast mode s 0

/-- The integer `x` rounds to in a mode, signed. -/
noncomputable def roundInt (mode : Mode) (v : ℝ) : ℤ :=
  Ext.signed (decide (v < 0)) (gridRound mode (decide (v < 0)) |v|)

theorem roundToIntegral_eq (mode : Mode) (hx : x.isFinite) (h0 : roundInt mode x.toReal ≠ 0) :
    roundToIntegral mode x = roundReal mode (roundInt mode x.toReal) := by
  have hx0 : x.toReal ≠ 0 := by
    intro h; apply h0; simp [roundInt, h, Ext.signed, gridRound_zero]
  obtain ⟨lx, hlx, hX⟩ := decode_num hx hx0
  have vX := (decode_exact hx).2; rw [hlx] at vX
  have hsx : lx.sign = decide (x.toReal < 0) := by
    have := (hX.denotes).2.1; rwa [vX] at this
  obtain ⟨hR, vR⟩ := Ext.roundToIntegral_exact mode hX
  rw [vX, hsx] at vR
  have hv : (Ext.roundToIntegral mode (.num lx)).toReal = (roundInt mode x.toReal : ℝ) := by
    rw [vR, roundInt, Ext.signed_cast]
  unfold roundToIntegral
  rw [hlx, round_exact mode hR (by rw [hv]; exact_mod_cast h0), hv]

theorem toInt_eq (mode : Mode) (hx : x.isFinite) :
    toInt mode x = .int (roundInt mode x.toReal) := by
  obtain ⟨hX, vX⟩ := decode_exact hx
  unfold toInt
  revert hX vX
  cases hd : x.decode <;> intro hX vX <;> simp only [Ext.IsExact] at hX
  · simp only [Ext.toReal] at vX
    simp [roundInt, ← vX, Ext.signed, gridRound_zero]
  · rename_i l
    have hl : l.loc.Locates l.mant (|(Ext.num l).toReal| / 2 ^ l.ex) := by
      rw [hX.1, Ext.abs_toReal_num]; simp only [Loc.Locates]; field_simp
    have hr := roundAt_eq mode 0 l hl (Or.inr hX.1)
    simp only [zpow_zero, div_one] at hr
    have hs : l.sign = decide (x.toReal < 0) := by
      have := ((Ext.IsExact.denotes (r := .num l) hX)).2.1; rwa [vX] at this
    dsimp only
    rw [hr, vX, hs, roundInt]

end IEEEFloat

end Aeneas.Std.IEEE
