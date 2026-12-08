module
public import Aeneas.Std.Float.Glue.Casts
public import Aeneas.Std.Float.Lemmas.Sign
@[expose] public section

/-!
# Float-to-integer and float-to-float casts (lemma library A)

- `toIntSat` (Rust's `x as I`) always lands in `[lo, hi]` when `lo ≤ 0 ≤ hi`, is `0` on a NaN and
  `lo`/`hi` on `∓∞`, and agrees with `toIntUnchecked` wherever the latter is defined.
- The glue casts `toUScalarSat`/`toIScalarSat` do not wrap: their `val` is exactly the saturated
  integer, with the bounds of the integer type (`UScalar.max`, `IScalar.min`, `IScalar.max`).
- `to_int_unchecked` is defined exactly when the truncation is in range, and then it is the
  saturating cast (`toUScalarOutcome_ok`, `toIScalarOutcome_ok`).
- A float-to-float cast of a NaN is the arithmetic NaN, and an integer-to-float cast is never one.
-/

namespace Aeneas.Std.FScalar

open IEEE

variable {ty : FScalarTy}

/-! ## The bounds of the integer types -/

theorem intBounds_unsigned (w : Nat) : intBounds false w = (0, ((2 ^ w : Nat) : Int) - 1) := rfl

theorem intBounds_signed (w : Nat) :
    intBounds true w = (-((2 ^ (w - 1) : Nat) : Int), ((2 ^ (w - 1) : Nat) : Int) - 1) := rfl

theorem intBounds_UScalar (ity : UScalarTy) :
    intBounds false ity.numBits = (0, (UScalar.max ity : Int)) := by
  rw [intBounds_unsigned, UScalar.max_def]
  have := Nat.two_pow_pos ity.numBits
  simp only [Prod.mk.injEq, true_and]; omega

theorem intBounds_IScalar (ity : IScalarTy) :
    intBounds true ity.numBits = (IScalar.min ity, IScalar.max ity) := by
  rw [intBounds_signed, IScalar.min_def, IScalar.max_def]; push_cast; rfl

/-! ## `x as I`: truncating, saturating, NaN to zero -/

theorem toIntSat_eq (lo hi : Int) (x : FScalar ty) : toIntSat lo hi x =
    match IEEEFloat.toInt .rtz x.toCore with
    | .nan => 0
    | .inf s => if s then lo else hi
    | .int z => Max.max lo (Min.min hi z) := rfl

/-- `toInt` of a NaN pattern is `.nan`. -/
theorem _root_.Aeneas.Std.IEEE.IEEEFloat.toInt_of_isNaN {e m : Nat} {x : IEEEFloat e m}
    (h : x.isNaN = true) (mode : Mode) : x.toInt mode = .nan := by
  unfold IEEEFloat.toInt IEEEFloat.decode
  simp only [IEEEFloat.isNaN, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  simp [h.1, h.2]

/-- A NaN becomes `0`. -/
theorem toIntSat_of_isNaN (lo hi : Int) {x : FScalar ty} (h : x.isNaN = true) : toIntSat lo hi x = 0 := by
  rw [toIntSat_eq, IEEEFloat.toInt_of_isNaN h]

@[simp] theorem toIntSat_nan (lo hi : Int) : toIntSat lo hi (.nan : FScalar ty) = 0 :=
  toIntSat_of_isNaN lo hi isNaN_nan

/-- `-∞` becomes the lower bound and `+∞` the upper one. -/
theorem toIntSat_inf (lo hi : Int) (s : Bool) :
    toIntSat lo hi (.bits (IEEEFloat.inf s) : FScalar ty) = if s then lo else hi := by
  rw [toIntSat_eq]
  have hinf : (IEEEFloat.inf s : IEEEFloat ty.e ty.m).decode = .inf s := by
    unfold IEEEFloat.decode; simp
  show (match IEEEFloat.toInt .rtz (IEEEFloat.inf s) with
    | .nan => 0 | .inf s => if s then lo else hi | .int z => Max.max lo (Min.min hi z)) = _
  unfold IEEEFloat.toInt; rw [hinf]

/-- **The saturated cast lands in range.** -/
theorem toIntSat_mem {lo hi : Int} (h0 : lo ≤ 0) (h1 : 0 ≤ hi) (x : FScalar ty) :
    lo ≤ toIntSat lo hi x ∧ toIntSat lo hi x ≤ hi := by
  rw [toIntSat_eq]
  split
  · omega
  · split <;> omega
  · rename_i z _; constructor
    · exact Int.le_max_left _ _
    · exact Int.max_le.2 ⟨by omega, Int.min_le_left _ _⟩

/-- In range, the saturated cast is the truncation. -/
theorem toIntSat_of_int {lo hi : Int} {x : FScalar ty} {z : Int}
    (hz : IEEEFloat.toInt .rtz x.toCore = .int z) (hlo : lo ≤ z) (hhi : z ≤ hi) :
    toIntSat lo hi x = z := by
  rw [toIntSat_eq, hz]; simp only; rw [Int.min_eq_right hhi, Int.max_eq_right hlo]

/-! ## `to_int_unchecked` -/

/-- `to_int_unchecked` is defined exactly when the truncation is a finite integer in range. -/
theorem toIntUnchecked_eq_ok_iff {lo hi : Int} {x : FScalar ty} {z : Int} :
    toIntUnchecked lo hi x = .ok z ↔ IEEEFloat.toInt .rtz x.toCore = .int z ∧ lo ≤ z ∧ z ≤ hi := by
  unfold toIntUnchecked
  split
  · rename_i z' h; rw [h]; split
    · simp only [Outcome.ok.injEq, IntResult.int.injEq]
      constructor
      · rintro rfl; omega
      · rintro ⟨rfl, -⟩; rfl
    · simp only [reduceCtorEq, false_iff, not_and, IntResult.int.injEq]; omega
  · rename_i h; simp only [reduceCtorEq, false_iff, not_and]
    intro h'; exact absurd h' (h _)

/-- Where `to_int_unchecked` is defined, it agrees with the saturating `as` cast. -/
theorem toIntSat_of_toIntUnchecked {lo hi : Int} {x : FScalar ty} {z : Int}
    (h : toIntUnchecked lo hi x = .ok z) : toIntSat lo hi x = z := by
  obtain ⟨hz, hlo, hhi⟩ := toIntUnchecked_eq_ok_iff.1 h
  exact toIntSat_of_int hz hlo hhi

/-- `to_int_unchecked` of a NaN is undefined behaviour. -/
theorem toIntUnchecked_of_isNaN (lo hi : Int) {x : FScalar ty} (h : x.isNaN = true) :
    toIntUnchecked lo hi x = .undef := by
  unfold toIntUnchecked; rw [IEEEFloat.toInt_of_isNaN h]

/-! ## The casts to Aeneas's machine integers do not wrap -/

theorem toUScalarSat_val (ity : UScalarTy) (x : FScalar ty) :
    ((toUScalarSat ity x).val : Int) = toIntSat 0 (UScalar.max ity) x := by
  have hb := intBounds_UScalar ity
  have hmax : UScalar.max ity < 2 ^ ity.numBits := by
    rw [UScalar.max_def]; have := Nat.two_pow_pos ity.numBits; omega
  obtain ⟨h0, h1⟩ := toIntSat_mem (lo := 0) (hi := UScalar.max ity) le_rfl (by omega) x
  simp only [toUScalarSat, hb, UScalar.val, BitVec.toNat_ofNat]
  generalize toIntSat 0 (UScalar.max ity) x = t at h0 h1 ⊢
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem toIScalarSat_val (ity : IScalarTy) (x : FScalar ty) :
    (toIScalarSat ity x).val = toIntSat (IScalar.min ity) (IScalar.max ity) x := by
  have hb := intBounds_IScalar ity
  have hn := ity.numBits_nonzero
  have hmin := IScalar.min_def ity
  have hmax := IScalar.max_def ity
  have hp : (2 : Int) ^ ity.numBits = 2 * 2 ^ (ity.numBits - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  have hpos : (0 : Int) < 2 ^ (ity.numBits - 1) := by positivity
  obtain ⟨h0, h1⟩ := toIntSat_mem (lo := IScalar.min ity) (hi := IScalar.max ity) (by omega) (by omega) x
  simp only [toIScalarSat, hb, IScalar.val, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le
  · push_cast; rw [hp]; omega
  · push_cast; rw [hp]; omega

/-- `to_int_unchecked` into an unsigned type, where defined, is the saturating cast. -/
theorem toUScalarOutcome_ok {ity : UScalarTy} {x : FScalar ty} {v : UScalar ity}
    (h : toUScalarOutcome ity x = .ok v) : v = toUScalarSat ity x := by
  unfold toUScalarOutcome at h
  simp only [intBounds_UScalar] at h
  cases hu : toIntUnchecked 0 (UScalar.max ity) x with
  | ok z =>
    rw [hu] at h; simp only [Functor.map, Outcome.bind, Function.comp_apply, Outcome.ok.injEq] at h
    subst h
    simp only [toUScalarSat, intBounds_UScalar, toIntSat_of_toIntUnchecked hu]
  | _ => rw [hu] at h; cases h

/-- `to_int_unchecked` into a signed type, where defined, is the saturating cast. -/
theorem toIScalarOutcome_ok {ity : IScalarTy} {x : FScalar ty} {v : IScalar ity}
    (h : toIScalarOutcome ity x = .ok v) : v = toIScalarSat ity x := by
  unfold toIScalarOutcome at h
  simp only [intBounds_IScalar] at h
  cases hu : toIntUnchecked (IScalar.min ity) (IScalar.max ity) x with
  | ok z =>
    rw [hu] at h; simp only [Functor.map, Outcome.bind, Function.comp_apply, Outcome.ok.injEq] at h
    subst h
    simp only [toIScalarSat, intBounds_IScalar, toIntSat_of_toIntUnchecked hu]
  | _ => rw [hu] at h; cases h

/-! ## Casts into a float type -/

/-- An integer cast into a float type is never the arithmetic NaN. -/
theorem ofInt_ne_nan (ty : FScalarTy) (z : Int) : ofInt ty z ≠ .nan := by simp [ofInt]

/-- A float-to-float cast of a NaN is the arithmetic NaN. -/
theorem cast_of_isNaN {ty' : FScalarTy} {x : FScalar ty} (h : x.isNaN = true) : cast ty' x = .nan := by
  apply ofCore_of_isNaN
  have hd : x.toCore.decode = .nan := by
    have h' := h; simp only [FScalar.isNaN, IEEEFloat.isNaN, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq] at h'
    unfold IEEEFloat.decode; simp [h'.1, h'.2]
  show (IEEEFloat.round .rne x.toCore.decode : IEEEFloat ty'.e ty'.m).isNaN = true
  rw [hd]; exact IEEEFloat.qnan_isNaN (FScalarTy.one_le_m ty')

end Aeneas.Std.FScalar
