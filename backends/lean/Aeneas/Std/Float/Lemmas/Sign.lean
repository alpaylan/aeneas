module
public import Aeneas.Std.Float.Rust
public import Aeneas.Std.Float.Lemmas.Fields
@[expose] public section

/-!
# NaN-ness and the bitwise sign operations of the Rust layer (lemma library A)

- `isNaN`: `nan` is a NaN, `bits x` is one exactly when `x` is a NaN pattern, and an arithmetic
  result (`ofCore`) is `nan` exactly when the core returns a NaN. Every arithmetic operation of
  class A (`add`, `sqrt`, `floor`, …) returns `nan` on a NaN operand (`arith*_of_isNaN`).
- `neg`, `abs` (= `fabs`) and `copysign` are bitwise (class B): they act on the sign bit only, so
  they preserve NaN-ness, and they satisfy the sign algebra of `Lemmas/Fields.lean` on `bits`.
  On the arithmetic NaN `nan` they give `nan` again (its payload stays unknown), except that
  `copysign x nan` is a choice (class E).
-/

namespace Aeneas.Std.FScalar

open IEEE

variable {ty : FScalarTy}

/-! ## The formats -/

theorem FScalarTy.one_le_m (ty : FScalarTy) : 1 ≤ ty.m := by cases ty <;> decide

/-- The core's NaN placeholder is a NaN (in every format with a fraction field). -/
theorem _root_.Aeneas.Std.IEEE.IEEEFloat.qnan_isNaN {e m : Nat} (hm : 1 ≤ m) :
    (IEEEFloat.qnan : IEEEFloat e m).isNaN = true := by
  have hf : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold IEEEFloat.qnan IEEEFloat.isNaN
  rw [IEEEFloat.ofFields_biasedExp _ (IEEEFloat.expSpecial_lt e) hf,
    IEEEFloat.ofFields_frac _ (IEEEFloat.expSpecial_lt e) hf]
  have := Nat.two_pow_pos (m - 1)
  simp

/-! ## NaN-ness -/

@[simp] theorem isNaN_nan : (FScalar.nan : FScalar ty).isNaN = true :=
  IEEEFloat.qnan_isNaN (FScalarTy.one_le_m ty)

@[simp] theorem isNaN_bits (x : IEEEFloat ty.e ty.m) : (FScalar.bits x).isNaN = x.isNaN := rfl

theorem isNaN_iff (x : FScalar ty) : x.isNaN = true ↔ x = .nan ∨ ∃ b, x = .bits b ∧ b.isNaN = true := by
  cases x <;> simp

@[simp] theorem toCore_isNaN (x : FScalar ty) : x.toCore.isNaN = x.isNaN := rfl

/-- `ofCore`: the arithmetic NaN exactly for NaN results, the bits otherwise. -/
theorem ofCore_of_isNaN {x : IEEEFloat ty.e ty.m} (h : x.isNaN = true) : ofCore x = .nan := by
  simp [ofCore, h]

theorem ofCore_of_not_isNaN {x : IEEEFloat ty.e ty.m} (h : x.isNaN = false) : ofCore x = .bits x := by
  simp [ofCore, h]

@[simp] theorem isNaN_ofCore (x : IEEEFloat ty.e ty.m) : (ofCore x).isNaN = x.isNaN := by
  cases h : x.isNaN
  · rw [ofCore_of_not_isNaN h]; exact h
  · rw [ofCore_of_isNaN h]; exact isNaN_nan

theorem ofCore_ne_bits_of_isNaN {x : IEEEFloat ty.e ty.m} (b : IEEEFloat ty.e ty.m) :
    ofCore x = .bits b → b.isNaN = false := by
  unfold ofCore; split
  · simp
  · rename_i h; simp only [bits.injEq]; rintro rfl; simpa using h

/-- A literal is the arithmetic NaN exactly when its bits are a NaN pattern. -/
theorem lit_eq (n : Nat) :
    lit ty n = if (IEEEFloat.ofBits n : IEEEFloat ty.e ty.m).isNaN then .nan else .bits (.ofBits n) := rfl

/-! ## The NaN rule of arithmetic (class A) -/

/-- The core returns a NaN on a NaN operand, so an arithmetic operation returns `nan`. -/
theorem arith1_of_isNaN {f : IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m}
    (hf : ∀ a, a.isNaN = true → (f a).isNaN = true) {x : FScalar ty} (hx : x.isNaN = true) :
    arith1 f x = .nan := ofCore_of_isNaN (hf _ hx)

theorem arith2_of_isNaN {f : IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m}
    (hf : ∀ a b, a.isNaN = true ∨ b.isNaN = true → (f a b).isNaN = true) {x y : FScalar ty}
    (h : x.isNaN = true ∨ y.isNaN = true) : arith2 f x y = .nan := ofCore_of_isNaN (hf _ _ h)

/-- An arithmetic result is never a NaN *pattern*: a NaN result is always the tag `nan`. -/
theorem arith1_ne_bits_nan (f : IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m) (x : FScalar ty)
    (b : IEEEFloat ty.e ty.m) (h : arith1 f x = .bits b) : b.isNaN = false :=
  ofCore_ne_bits_of_isNaN b h

theorem arith2_ne_bits_nan (f : IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m)
    (x y : FScalar ty) (b : IEEEFloat ty.e ty.m) (h : arith2 f x y = .bits b) : b.isNaN = false :=
  ofCore_ne_bits_of_isNaN b h

/-! ## Negation, absolute value, `copysign` (class B) -/

@[simp] theorem neg_bits (x : IEEEFloat ty.e ty.m) : neg (.bits x) = .bits x.neg := rfl
@[simp] theorem neg_nan : neg (.nan : FScalar ty) = .nan := rfl
@[simp] theorem abs_bits (x : IEEEFloat ty.e ty.m) : abs (.bits x) = .bits x.abs := rfl
@[simp] theorem abs_nan : abs (.nan : FScalar ty) = .nan := rfl
theorem abs_eq_fabs (x : FScalar ty) : abs x = fabs x := rfl

@[simp] theorem neg_neg (x : FScalar ty) : neg (neg x) = x := by cases x <;> simp
@[simp] theorem abs_abs (x : FScalar ty) : abs (abs x) = abs x := by cases x <;> simp
@[simp] theorem abs_neg (x : FScalar ty) : abs (neg x) = abs x := by cases x <;> simp
theorem neg_inj {x y : FScalar ty} : neg x = neg y ↔ x = y :=
  ⟨fun h => by rw [← neg_neg x, h, neg_neg], fun h => h ▸ rfl⟩

@[simp] theorem isNaN_neg (x : FScalar ty) : (neg x).isNaN = x.isNaN := by cases x <;> simp
@[simp] theorem isNaN_abs (x : FScalar ty) : (abs x).isNaN = x.isNaN := by cases x <;> simp

/-- A value whose sign bit is known to be clear is its own absolute value. -/
theorem abs_of_sign {x : IEEEFloat ty.e ty.m} (h : x.sign = false) : abs (.bits x) = .bits x := by
  simp [IEEEFloat.abs_of_sign h]

theorem copysign_nan_left (y : FScalar ty) : copysign .nan y = .ok .nan := by cases y <;> rfl

theorem copysign_bits (x y : IEEEFloat ty.e ty.m) :
    copysign (.bits x) (.bits y) = .ok (.bits (x.copySign y)) := rfl

/-- Copying the sign of the arithmetic NaN is a choice between `|x|` and `-|x|`, which differ. -/
theorem copysign_bits_nan (x : IEEEFloat ty.e ty.m) : copysign (.bits x) .nan = .nondet := by
  simp [copysign, choose, IEEEFloat.neg_ne_self]

/-- `signum` of a non-NaN value is `±1` with its sign. -/
theorem signum_bits {x : IEEEFloat ty.e ty.m} (h : x.isNaN = false) :
    signum (.bits x) = .bits ((IEEEFloat.ofInt .rne 1).copySign x) := by simp [signum, h]

theorem signum_of_isNaN {x : FScalar ty} (h : x.isNaN = true) : signum x = .nan := by
  cases x
  · simp_all [signum]
  · rfl

end Aeneas.Std.FScalar
