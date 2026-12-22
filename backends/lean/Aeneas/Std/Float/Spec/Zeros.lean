module
public import Aeneas.Std.Float.Spec.Ops
@[expose] public section

/-!
# Exact zero results and their signs (IEEE 754-2019 §6.3)

`Ops.lean` covers the operations whose real result is nonzero. When the result is exactly zero,
`round` is not involved and the sign comes from the IEEE rules:

| operation | zero result |
|---|---|
| `add x y` | `sumZeroSign mode x.sign y.sign`: the common sign, or `-` only under `rdn` |
| `sub x y` | `sumZeroSign mode x.sign (!y.sign)` |
| `mul x y` | `x.sign != y.sign` |
| `fma x y z` | `sumZeroSign mode (x.sign != y.sign) z.sign` |
| `div x y`, `y ≠ 0` | `x.sign != y.sign` (and `x / ±0` is `±∞` for `x ≠ 0`, `0 / 0` is NaN) |
| `sqrt x` | `x.sign` (and the root of a negative is NaN) |
| `fmod x y`, `roundToIntegral mode x` | `x.sign` |
-/

namespace Aeneas.Std.IEEE

namespace Ext

/-- The sign bit of an `Ext` (`false` for NaN). -/
def signOf : Ext → Bool
  | .nan => false
  | .inf s | .zero s => s
  | .num x => x.sign

theorem IsExact.toReal_ne_zero {l : Located} (h : (Ext.num l).IsExact) :
    (Ext.num l).toReal ≠ 0 := by
  have h1 := h.denotes; simp only [Denotes] at h1; exact h1.1

/-- An exact value with real value zero is a zero. -/
theorem IsExact.eq_zero {r : Ext} (h : r.IsExact) (h0 : r.toReal = 0) : r = .zero r.signOf := by
  cases r with
  | zero s => rfl
  | num l => exact absurd h0 (IsExact.toReal_ne_zero h)
  | _ => exact h.elim

theorem sumZeroSign_ne (mode : Mode) {sx sy : Bool} (h : sx ≠ sy) :
    sumZeroSign mode sx sy = (mode == .rdn) := by
  unfold sumZeroSign; cases sx <;> cases sy <;> simp_all

/-- Nonzero exact values with a zero sum have opposite signs. -/
theorem sign_ne_of_sum_zero {a b : Located} (ha : (Ext.num a).IsExact) (hb : (Ext.num b).IsExact)
    (h0 : (Ext.num a).toReal + (Ext.num b).toReal = 0) : a.sign ≠ b.sign := by
  intro hs
  have pa : (0 : ℝ) < a.mant * 2 ^ a.ex := mul_pos (by exact_mod_cast ha.2) (zpow_pos (by norm_num) _)
  have pb : (0 : ℝ) < b.mant * 2 ^ b.ex := mul_pos (by exact_mod_cast hb.2) (zpow_pos (by norm_num) _)
  rw [toReal_num, toReal_num, ← hs, mul_assoc, mul_assoc, ← mul_add] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · revert h; unfold signR; split <;> norm_num
  · linarith

/-- **An exact zero sum.** -/
theorem add_zero_sign (mode : Mode) {x y : Ext} (hx : x.IsExact) (hy : y.IsExact)
    (h0 : x.toReal + y.toReal = 0) : add mode x y = .zero (sumZeroSign mode x.signOf y.signOf) := by
  obtain ⟨hA, vA⟩ := add_exact mode hx hy
  rw [h0] at vA
  cases x <;> cases y <;> simp only [IsExact] at hx hy
  · rfl
  · rename_i s b; simp only [toReal, zero_add] at h0
    exact absurd h0 (IsExact.toReal_ne_zero (l := b) hy)
  · rename_i a s; simp only [toReal, _root_.add_zero] at h0
    exact absurd h0 (IsExact.toReal_ne_zero (l := a) hx)
  · rename_i a b
    have hs := sign_ne_of_sum_zero (a := a) (b := b) hx hy h0
    have := hA.eq_zero vA
    rw [this]; congr 1
    revert this; unfold add ofDyadic; dsimp only
    split_ifs
    · intro _; simp only [signOf]; rw [sumZeroSign_ne mode hs, sumZeroSign_ne mode (by decide)]
    · intro h; cases h

/-- A dyadic that is a zero is the zero with the given sign. -/
theorem ofDyadic_eq_zero {z : Bool} {t ex : ℤ} {s : Bool} (h : ofDyadic z t ex = .zero s) : s = z := by
  unfold ofDyadic at h; split_ifs at h; cases h; rfl

theorem signOf_neg {x : Ext} (hx : x.IsExact) : x.neg.signOf = !x.signOf := by
  cases x <;> simp only [IsExact] at hx <;> rfl

theorem signOf_mul {x y : Ext} (hx : x.IsExact) (hy : y.IsExact) :
    (mul x y).signOf = (x.signOf != y.signOf) := by
  cases x <;> cases y <;> simp only [IsExact] at hx hy <;> rfl

/-- **An exact zero product**: the sign is the exclusive or of the signs. -/
theorem mul_zero_sign {x y : Ext} (hx : x.IsExact) (hy : y.IsExact) (h0 : x.toReal * y.toReal = 0) :
    mul x y = .zero (x.signOf != y.signOf) := by
  obtain ⟨hM, vM⟩ := mul_exact hx hy
  rw [h0] at vM
  rw [hM.eq_zero vM, signOf_mul hx hy]

theorem fma_zero_sign (mode : Mode) {x y z : Ext} (hx : x.IsExact) (hy : y.IsExact) (hz : z.IsExact)
    (h0 : x.toReal * y.toReal + z.toReal = 0) :
    fma mode x y z = .zero (sumZeroSign mode (x.signOf != y.signOf) z.signOf) := by
  obtain ⟨hM, vM⟩ := mul_exact hx hy
  unfold fma; rw [add_zero_sign mode hM hz (by rw [vM]; exact h0), signOf_mul hx hy]

end Ext

namespace IEEEFloat

variable {e m : Nat} {x y z : IEEEFloat e m}

theorem decode_signOf (hx : x.isFinite = true) : x.decode.signOf = x.sign := by
  unfold isFinite at hx
  have h1 : ¬ x.biasedExp = expSpecial e := by simpa using hx
  unfold decode; simp only [h1, reduceIte]
  split
  · split <;> rfl
  · rfl

theorem round_zero (mode : Mode) (s : Bool) : round (e := e) (m := m) mode (.zero s) = zero s := rfl

/-- `x + y = 0` exactly: a zero with the common sign, or `-0` only when rounding down. -/
theorem add_eq_zero (mode : Mode) (hx : x.isFinite) (hy : y.isFinite)
    (h0 : x.toReal + y.toReal = 0) : add mode x y = zero (Ext.sumZeroSign mode x.sign y.sign) := by
  obtain ⟨hX, vX⟩ := decode_exact hx; obtain ⟨hY, vY⟩ := decode_exact hy
  unfold add
  rw [Ext.add_zero_sign mode hX hY (by rw [vX, vY]; exact h0), decode_signOf hx, decode_signOf hy]
  rfl

theorem sub_eq_zero (mode : Mode) (hx : x.isFinite) (hy : y.isFinite)
    (h0 : x.toReal - y.toReal = 0) :
    sub mode x y = zero (Ext.sumZeroSign mode x.sign (!y.sign)) := by
  obtain ⟨hX, vX⟩ := decode_exact hx; obtain ⟨hY, vY⟩ := decode_exact hy
  obtain ⟨hN, vN⟩ := neg_exact hY
  unfold sub
  rw [Ext.add_zero_sign mode hX hN (by rw [vX, vN, vY]; linarith), decode_signOf hx,
    Ext.signOf_neg hY, decode_signOf hy]
  rfl

/-- `x · y = 0` exactly: a zero whose sign is the exclusive or of the signs. -/
theorem mul_eq_zero (mode : Mode) (hx : x.isFinite) (hy : y.isFinite)
    (h0 : x.toReal * y.toReal = 0) : mul mode x y = zero (x.sign != y.sign) := by
  obtain ⟨hX, vX⟩ := decode_exact hx; obtain ⟨hY, vY⟩ := decode_exact hy
  unfold mul
  rw [Ext.mul_zero_sign hX hY (by rw [vX, vY]; exact h0), decode_signOf hx, decode_signOf hy]
  rfl

/-- `x · y + z = 0` exactly: the sign rules of `mul`, then of `add` (IEEE §5.4.1). -/
theorem fma_eq_zero (mode : Mode) (hx : x.isFinite) (hy : y.isFinite) (hz : z.isFinite)
    (h0 : x.toReal * y.toReal + z.toReal = 0) :
    fma mode x y z = zero (Ext.sumZeroSign mode (x.sign != y.sign) z.sign) := by
  obtain ⟨hX, vX⟩ := decode_exact hx; obtain ⟨hY, vY⟩ := decode_exact hy
  obtain ⟨hZ, vZ⟩ := decode_exact hz
  unfold fma
  rw [Ext.fma_zero_sign mode hX hY hZ (by rw [vX, vY, vZ]; exact h0), decode_signOf hx,
    decode_signOf hy, decode_signOf hz]
  rfl

/-- A zero divided by a nonzero finite value is a zero with the exclusive or of the signs. -/
theorem div_eq_zero (mode : Mode) (hx : x.isFinite) (hy : y.isFinite) (hx0 : x.toReal = 0)
    (hy0 : y.toReal ≠ 0) : div mode x y = zero (x.sign != y.sign) := by
  obtain ⟨hX, vX⟩ := decode_exact hx
  obtain ⟨ly, hly, -⟩ := decode_num hy hy0
  have hz := hX.eq_zero (by rw [vX]; exact hx0)
  rw [decode_signOf hx] at hz
  have hs := decode_signOf hy; rw [hly] at hs
  unfold div; rw [hz, hly]; obtain ⟨sy, _, _, _⟩ := ly; simp only [Ext.signOf] at hs
  rw [← hs]; rfl

/-- **Division by zero** (IEEE §7.3): a nonzero finite value divided by `±0` is the infinity
with the exclusive or of the signs. -/
theorem div_zero_eq (mode : Mode) (hx : x.isFinite) (hy : y.isFinite) (hx0 : x.toReal ≠ 0)
    (hy0 : y.toReal = 0) : div mode x y = inf (x.sign != y.sign) := by
  obtain ⟨lx, hlx, -⟩ := decode_num hx hx0
  obtain ⟨hY, vY⟩ := decode_exact hy
  have hz := hY.eq_zero (by rw [vY]; exact hy0)
  rw [decode_signOf hy] at hz
  have hs := decode_signOf hx; rw [hlx] at hs
  unfold div; rw [hz, hlx]; obtain ⟨sx, _, _, _⟩ := lx; simp only [Ext.signOf] at hs
  rw [← hs]; rfl

/-- `0 / 0` is NaN (IEEE §7.2). -/
theorem div_zero_zero (mode : Mode) (hx : x.isFinite) (hy : y.isFinite) (hx0 : x.toReal = 0)
    (hy0 : y.toReal = 0) : div mode x y = qnan := by
  obtain ⟨hX, vX⟩ := decode_exact hx; obtain ⟨hY, vY⟩ := decode_exact hy
  unfold div
  rw [hX.eq_zero (by rw [vX]; exact hx0), hY.eq_zero (by rw [vY]; exact hy0)]; rfl

/-- `sqrt (±0) = ±0`. -/
theorem sqrt_eq_zero (mode : Mode) (hx : x.isFinite) (hx0 : x.toReal = 0) :
    sqrt mode x = zero x.sign := by
  obtain ⟨hX, vX⟩ := decode_exact hx
  unfold sqrt; rw [hX.eq_zero (by rw [vX]; exact hx0), decode_signOf hx]; rfl

/-- The square root of a negative finite value is NaN (IEEE §7.2). -/
theorem sqrt_neg (mode : Mode) (hx : x.isFinite) (hx0 : x.toReal < 0) : sqrt mode x = qnan := by
  obtain ⟨lx, hlx, hX⟩ := decode_num hx hx0.ne
  have hs : lx.sign = true := by
    have vX := (decode_exact hx).2; rw [hlx] at vX
    have := (hX.denotes).2.1; rw [vX] at this; simpa [hx0] using this
  unfold sqrt; rw [hlx]; simp only [Ext.sqrt, hs, reduceIte]; rfl

/-- A zero remainder has the sign of the dividend. -/
theorem fmod_eq_zero (hx : x.isFinite) (hy : y.isFinite) (hy0 : y.toReal ≠ 0)
    (h0 : signR (decide (x.toReal < 0)) *
      (|x.toReal| - ⌊|x.toReal| / |y.toReal|⌋₊ * |y.toReal|) = 0) :
    fmod x y = zero x.sign := by
  obtain ⟨ly, hly, hY⟩ := decode_num hy hy0
  obtain ⟨hX, vX⟩ := decode_exact hx
  have vY := (decode_exact hy).2; rw [hly] at vY
  have hsx := decode_signOf hx
  unfold fmod
  revert hX vX hsx
  cases hd : x.decode <;> intro hX vX hsx <;> simp only [Ext.IsExact] at hX
  · simp only [Ext.signOf] at hsx; rw [hly, ← hsx]; rfl
  · rename_i lx
    obtain ⟨hF, vF⟩ := Ext.fmod_exact (x := lx) hY
    have hs : lx.sign = decide (x.toReal < 0) := by
      have := ((Ext.IsExact.denotes (r := .num lx) hX)).2.1; rwa [vX] at this
    rw [vX, vY, hs] at vF
    simp only [Ext.signOf] at hsx
    have hz := hF.eq_zero (by rw [vF]; exact h0)
    generalize (Ext.fmod (.num lx) (.num ly)).signOf = S at hz
    have hS : S = lx.sign := by
      have h' := hz; unfold Ext.fmod at h'; dsimp only at h'; exact Ext.ofDyadic_eq_zero h'
    rw [hly, hz, hS, hsx]; rfl

/-- A value that rounds to the integer zero becomes a zero with its own sign. -/
theorem roundToIntegral_eq_zero (mode : Mode) (hx : x.isFinite)
    (h0 : roundInt mode x.toReal = 0) : roundToIntegral mode x = zero x.sign := by
  obtain ⟨hX, vX⟩ := decode_exact hx
  have hsx := decode_signOf hx
  unfold roundToIntegral
  revert hX vX hsx
  cases hd : x.decode <;> intro hX vX hsx <;> simp only [Ext.IsExact] at hX
  · simp only [Ext.signOf] at hsx; rw [← hsx]; rfl
  · rename_i lx
    obtain ⟨hR, vR⟩ := Ext.roundToIntegral_exact mode hX
    have hs : lx.sign = decide (x.toReal < 0) := by
      have := ((Ext.IsExact.denotes (r := .num lx) hX)).2.1; rwa [vX] at this
    rw [vX, hs] at vR
    have hv : (Ext.roundToIntegral mode (.num lx)).toReal = 0 := by
      rw [vR, ← Ext.signed_cast]; exact_mod_cast h0
    simp only [Ext.signOf] at hsx
    have hz := hR.eq_zero hv
    generalize (Ext.roundToIntegral mode (.num lx)).signOf = S at hz
    have hS : S = lx.sign := by
      have h' := hz; unfold Ext.roundToIntegral at h'; dsimp only at h'
      split_ifs at h'; cases h'; rfl
    rw [hz, hS, hsx]; rfl

end IEEEFloat

end Aeneas.Std.IEEE
