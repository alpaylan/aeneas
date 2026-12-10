module
public import Aeneas.Std.Float.Glue.Casts
public import Aeneas.Std.Float.Lemmas.Rust
@[expose] public section

/-!
# `usize`/`isize` casts that do not depend on the platform

The width of `usize` and `isize` is `System.Platform.numBits` (32 or 64), which the kernel does
not reduce, so `float_eval` leaves every term that mentions it alone (`platformDependent`). But a
cast between a float and `usize`/`isize` whose value fits in 32 bits is the same on both
platforms. These lemmas state that, with the 32-bit bounds as decidable side conditions:

- `toIntSat_widen`: widening the bounds of a saturating cast does not change a value that is
  strictly inside the narrower bounds (or on a lower bound that both share);
- `toUScalarSat_usize` / `toIScalarSat_isize`: `x as usize` / `x as isize` is the value of the
  32-bit saturating cast, when that is not saturated (`toIntSat` is closed when `x` is, so
  `float_eval` evaluates it, and decides the side condition);
- `ofUScalar_usize` / `ofIScalar_isize`: `n as f32` for a `usize`/`isize` literal below `2^32`
  (resp. in `[-2^31, 2^31)`) is `ofInt ty n`.

They are `simp` lemmas: on a symbolic argument the side condition is not discharged and nothing
is rewritten. The literals are stated with the width `System.Platform.numBits`, the simp normal
form of `UScalarTy.Usize.numBits` (`UScalarTy.Usize_numBits_eq`).
-/

namespace Aeneas.Std.FScalar

variable {fty : FScalarTy}

theorem numBits_ge_32 : 32 ≤ System.Platform.numBits := by
  cases System.Platform.numBits_eq <;> omega

theorem two_pow_32_le : (2 : Nat) ^ 32 ≤ 2 ^ System.Platform.numBits :=
  Nat.pow_le_pow_right (by decide) numBits_ge_32

/-- Widening the bounds of a saturating cast keeps a value strictly below the upper bound and
strictly above the lower bound (or on a lower bound both share). -/
theorem toIntSat_widen {lo hi lo' hi' : Int} (x : FScalar fty) (hl : lo' ≤ lo) (hh : hi ≤ hi')
    (hlo : lo < toIntSat lo hi x ∨ lo' = lo) (hhi : toIntSat lo hi x < hi) :
    toIntSat lo' hi' x = toIntSat lo hi x := by
  unfold toIntSat at *
  cases hc : IEEE.IEEEFloat.toInt IEEE.Mode.rtz x.toCore with
  | nan => rfl
  | inf s => cases s <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hlo hhi ⊢ <;> omega
  | int z => simp only [hc] at hlo hhi ⊢; omega

/-- `x as usize` is the 32-bit saturating cast when that is not saturated at the top. -/
@[simp] theorem toUScalarSat_usize (x : FScalar fty)
    (h : toIntSat 0 (2 ^ 32 - 1) x < 2 ^ 32 - 1) :
    toUScalarSat .Usize x = ⟨BitVec.ofNat _ (toIntSat 0 (2 ^ 32 - 1) x).toNat⟩ := by
  have hp := two_pow_32_le
  have hw : toIntSat 0 ((2 ^ UScalarTy.Usize.numBits : Nat) - 1) x = toIntSat 0 (2 ^ 32 - 1) x := by
    apply toIntSat_widen x (le_refl _) _ (Or.inr rfl) h
    simp only [UScalarTy.Usize_numBits_eq]
    omega
  simp only [toUScalarSat, intBounds, Bool.false_eq_true, ↓reduceIte, hw]

/-- `x as isize` is the 32-bit saturating cast when that is strictly inside the 32-bit bounds. -/
@[simp] theorem toIScalarSat_isize (x : FScalar fty)
    (h1 : -2 ^ 31 < toIntSat (-2 ^ 31) (2 ^ 31 - 1) x)
    (h2 : toIntSat (-2 ^ 31) (2 ^ 31 - 1) x < 2 ^ 31 - 1) :
    toIScalarSat .Isize x = ⟨BitVec.ofInt _ (toIntSat (-2 ^ 31) (2 ^ 31 - 1) x)⟩ := by
  have hp := two_pow_32_le
  have hn := numBits_ge_32
  have e : (2 : Nat) ^ (System.Platform.numBits - 1) ≥ 2 ^ 31 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hw : toIntSat (-((2 ^ (IScalarTy.Isize.numBits - 1) : Nat) : Int))
      (((2 ^ (IScalarTy.Isize.numBits - 1) : Nat) : Int) - 1) x
      = toIntSat (-2 ^ 31) (2 ^ 31 - 1) x := by
    apply toIntSat_widen x _ _ (Or.inl h1) h2 <;>
      simp only [IScalarTy.Isize_numBits_eq] <;> omega
  simp only [toIScalarSat, intBounds, ↓reduceIte, hw]

/-- `n as f` for a `usize` literal below `2^32`. -/
@[simp] theorem ofUScalar_usize (ty : FScalarTy) (n : Nat) (h : n < 2 ^ 32) :
    ofUScalar ty (⟨BitVec.ofNat System.Platform.numBits n⟩ : UScalar .Usize) = ofInt ty n := by
  have hp := two_pow_32_le
  simp only [ofUScalar, UScalar.val, BitVec.toNat_ofNat, UScalarTy.Usize_numBits_eq]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- `n as f` for an `isize` literal in `[-2^31, 2^31)`. -/
@[simp] theorem ofIScalar_isize (ty : FScalarTy) (n : Int) (h1 : -2 ^ 31 ≤ n) (h2 : n < 2 ^ 31) :
    ofIScalar ty (⟨BitVec.ofInt System.Platform.numBits n⟩ : IScalar .Isize) = ofInt ty n := by
  have hn := numBits_ge_32
  simp only [ofIScalar, IScalar.val, BitVec.toInt_ofInt, IScalarTy.Isize_numBits_eq]
  congr 1
  have e : (2 : Int) ^ (System.Platform.numBits - 1) ≥ 2 ^ 31 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 31 ≤ System.Platform.numBits - 1 by omega)
    exact_mod_cast this
  have e2 : ((2 ^ System.Platform.numBits : Nat) : Int) = 2 * 2 ^ (System.Platform.numBits - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le_mul_two <;> rw [e2] <;> omega

/-- `n as f` for an unsigned literal (`n#usize`, `n#u64`, `UScalar.ofNat n`): the literal's
value is `n`, on every platform for `usize`. -/
@[simp] theorem ofUScalar_ofNat (ty : FScalarTy) {ity : UScalarTy} (n : Nat) (h : n ≤ UScalar.cMax ity) :
    ofUScalar ty (UScalar.ofNat (ty := ity) n h) = ofInt ty n := by
  simp only [ofUScalar, UScalar.ofNat, UScalar.ofNatCore_val_eq]

/-- `n as f` for a signed literal (`n#isize`, `n#i32`, `IScalar.ofInt n`). -/
@[simp] theorem ofIScalar_ofInt (ty : FScalarTy) {ity : IScalarTy} (n : Int) (h) :
    ofIScalar ty (IScalar.ofInt (ty := ity) n h) = ofInt ty n := by
  simp only [ofIScalar, IScalar.ofInt, IScalar.ofInt_val_eq]

end Aeneas.Std.FScalar
