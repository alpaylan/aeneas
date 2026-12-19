module
public import Aeneas.Std.Float.Specs.Derive
public import Aeneas.Std.Float.Lemmas.Rust
public import Aeneas.Std.Float.Glue.Casts
public meta import Aeneas.Tactic.Step.Init
@[expose] public section

/-!
# The specs of the operations Rust does not determine (classes D and E)

DESIGN.md §4.2, §9 M4. An `Outcome`-valued operation reaches extracted code as
`(f xs).toResult`; its `step` spec says **when the model predicts the result and what it is**:

- the hypothesis is exactly the condition under which the outcome is `.ok` (no NaN for the
  escapes `to_bits`, `is_sign_*`, `total_cmp`; no `+0.0`/`-0.0` tie for `min`/`max`; ordered
  bounds for `clamp`; truncation in range for `to_int_unchecked`);
- the postcondition is the predicted value.

Each spec is the `step` form of an `Outcome` equation (`toBits_eq_ok`, `min_eq_ok`, …), and the
complement of each hypothesis is stated too (`toBits_nan`, `min_zero_neg_zero`, `clamp_panic`,
…): there the result is `fail nondeterministic`, `fail undef` or `fail panic`, never a value.
So no spec claims a value Rust does not guarantee, and the side conditions `step` leaves are the
real obligations of a proof about such code.

`Outcome.toResult_spec` is the general form, for any outcome: given `o = .ok v`, `o.toResult`
returns `v`. It is not a `step` lemma (it would match every outcome); the specs below are its
instances, and it can be used with `step with Outcome.toResult_spec h`.
-/

namespace Aeneas.Std

open Result WP IEEE

namespace Outcome

/-- An outcome predicted to be `v` runs as `ok v`. -/
theorem toResult_spec {α} {o : Outcome α} {v : α} (h : o = .ok v) : o.toResult ⦃ r => r = v ⦄ := by
  subst h; simp only [toResult, WP.spec_ok]

/-- `toResult_spec` with an arbitrary postcondition. -/
theorem toResult_spec_of {α} {o : Outcome α} {v : α} {P : α → Prop} (h : o = .ok v) (hp : P v) :
    o.toResult ⦃ P ⦄ := by
  subst h; simpa only [toResult, WP.spec_ok] using hp

theorem map_ok {α β} (f : α → β) (a : α) : f <$> (Outcome.ok a) = Outcome.ok (f a) := rfl

theorem map_nondet {α β} (f : α → β) : f <$> (Outcome.nondet : Outcome α) = .nondet := rfl

theorem map_undef {α β} (f : α → β) : f <$> (Outcome.undef : Outcome α) = .undef := rfl

/-- `ofOption` predicts exactly the `some` values. -/
@[step]
theorem ofOption.spec {α} (o : Option α) (h : o.isSome) :
    (ofOption o).toResult ⦃ a => o = some a ⦄ := by
  cases o with
  | none => cases h
  | some a => exact toResult_spec_of rfl rfl

theorem ofOption_none {α} : (ofOption (none : Option α)).toResult = .fail .nondeterministic := rfl

/-- `bind` predicts a value exactly when both stages do. -/
@[step]
theorem bind.spec {α β} (o : Outcome α) (f : α → Outcome β) (h : ∃ a b, o = .ok a ∧ f a = .ok b) :
    (o.bind f).toResult ⦃ b => ∃ a, o = .ok a ∧ f a = .ok b ⦄ := by
  obtain ⟨a, b, ho, hf⟩ := h
  subst ho
  exact toResult_spec_of hf ⟨a, rfl, hf⟩

end Outcome

/-- `choose` predicts the common value of its candidates. -/
@[step]
theorem choose.spec {α} [DecidableEq α] (c : α) (cs : List α) (h : cs.all (· = c)) :
    (choose c cs).toResult ⦃ r => r = c ⦄ :=
  Outcome.toResult_spec (by simp [choose, h])

/-- … and nothing when two candidates differ. -/
theorem choose_ne {α} [DecidableEq α] {c : α} {cs : List α} (h : ¬ cs.all (· = c)) :
    (choose c cs).toResult = .fail .nondeterministic := by
  simp only [choose, h]; rfl

namespace FScalar

variable {ty : FScalarTy}

/-! ## Escapes (class E): the bits of a value that is not the arithmetic NaN -/

theorem toBits_eq_ok {x : FScalar ty} (h : x ≠ .nan) : toBits x = .ok x.toCore.toNat := by
  cases x with
  | bits => rfl
  | nan => exact absurd rfl h

@[step]
theorem toBits.spec (x : FScalar ty) (h : x ≠ .nan) : (toBits x).toResult ⦃ n => n = x.toCore.toNat ⦄ :=
  Outcome.toResult_spec (toBits_eq_ok h)

theorem toBits_nan : (toBits (.nan : FScalar ty)).toResult = .fail .nondeterministic := rfl

@[step]
theorem toLeBytes.spec (x : FScalar ty) (h : x ≠ .nan) :
    (toLeBytes x).toResult ⦃ bs => bs = leBytes ty.numBytes x.toCore.toNat ⦄ :=
  Outcome.toResult_spec (by rw [toLeBytes, toBits_eq_ok h]; rfl)

@[step]
theorem toBeBytes.spec (x : FScalar ty) (h : x ≠ .nan) :
    (toBeBytes x).toResult ⦃ bs => bs = (leBytes ty.numBytes x.toCore.toNat).reverse ⦄ :=
  Outcome.toResult_spec (by rw [toBeBytes, toBits_eq_ok h]; rfl)

theorem toLeBytes_nan : (toLeBytes (.nan : FScalar ty)).toResult = .fail .nondeterministic := rfl
theorem toBeBytes_nan : (toBeBytes (.nan : FScalar ty)).toResult = .fail .nondeterministic := rfl

theorem isSignNegative_eq_ok {x : FScalar ty} (h : x ≠ .nan) : isSignNegative x = .ok x.signBit := by
  cases x with
  | bits => rfl
  | nan => exact absurd rfl h

@[step]
theorem isSignNegative.spec (x : FScalar ty) (h : x ≠ .nan) :
    (isSignNegative x).toResult ⦃ b => b = x.signBit ⦄ :=
  Outcome.toResult_spec (isSignNegative_eq_ok h)

@[step]
theorem isSignPositive.spec (x : FScalar ty) (h : x ≠ .nan) :
    (isSignPositive x).toResult ⦃ b => b = !x.signBit ⦄ :=
  Outcome.toResult_spec (by rw [isSignPositive, isSignNegative_eq_ok h]; rfl)

theorem isSignNegative_nan : (isSignNegative (.nan : FScalar ty)).toResult = .fail .nondeterministic := rfl
theorem isSignPositive_nan : (isSignPositive (.nan : FScalar ty)).toResult = .fail .nondeterministic := rfl

theorem totalCmp_eq_ok {x y : FScalar ty} (hx : x ≠ .nan) (hy : y ≠ .nan) :
    totalCmp x y = .ok (compare (totalKey x.toCore) (totalKey y.toCore)) := by
  cases x with
  | nan => exact absurd rfl hx
  | bits => cases y with
    | nan => exact absurd rfl hy
    | bits => rfl

@[step]
theorem totalCmp.spec (x y : FScalar ty) (hx : x ≠ .nan) (hy : y ≠ .nan) :
    (totalCmp x y).toResult ⦃ o => o = compare (totalKey x.toCore) (totalKey y.toCore) ⦄ :=
  Outcome.toResult_spec (totalCmp_eq_ok hx hy)

theorem totalCmp_nan_left (y : FScalar ty) : (totalCmp .nan y).toResult = .fail .nondeterministic := by
  cases y <;> rfl

theorem totalCmp_nan_right (x : FScalar ty) : (totalCmp x .nan).toResult = .fail .nondeterministic := by
  cases x <;> rfl

/-- `copysign` is determined unless it copies the sign *of* the arithmetic NaN onto a value. -/
theorem copysign_eq_ok {x y : FScalar ty} (h : x = .nan ∨ y ≠ .nan) :
    copysign x y = .ok (if x = .nan then .nan else .bits (x.toCore.copySign y.toCore)) := by
  cases x with
  | nan => cases y <;> rfl
  | bits a => cases y with
    | bits b => simp [copysign]
    | nan => simp at h

@[step]
theorem copysign.spec (x y : FScalar ty) (h : x = .nan ∨ y ≠ .nan) :
    (copysign x y).toResult ⦃ r => r = if x = .nan then .nan else .bits (x.toCore.copySign y.toCore) ⦄ :=
  Outcome.toResult_spec (copysign_eq_ok h)

theorem copysign_bits_nan (a : IEEEFloat ty.e ty.m) :
    (copysign (.bits a) .nan).toResult = .fail .nondeterministic := by
  rw [copysign_nan_right]; rfl

/-! ## Choices (class D): `min`/`max` on `+0.0` and `-0.0` -/

/-- The value `minimumNumberNsz` predicts: NaN-ignoring, and `x` on a tie. -/
theorem minimumNumberNsz_eq_ok {x y : FScalar ty} (h : eq x y = true → x = y) :
    minimumNumberNsz x y =
      .ok (if x.isNaN then (if y.isNaN then .nan else y) else if y.isNaN then x
           else if lt y x then y else x) := by
  unfold minimumNumberNsz
  cases hx : x.isNaN <;> cases hy : y.isNaN <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rw [partialCmp_of_not_nan hx hy]
  have hlt : lt y x = decide (y.key < x.key) := by
    rw [Bool.eq_iff_iff, lt_iff]; simp [hx, hy]
  rw [hlt]
  rcases Int.lt_trichotomy x.key y.key with hk | hk | hk
  · simp [compare_lt_iff_lt.mpr hk, Int.not_lt.mpr (Int.le_of_lt hk)]
  · have := h (eq_iff.mpr ⟨hx, hy, hk⟩); subst this
    simp [choose]
  · simp [compare_gt_iff_gt.mpr hk, hk]

/-- The value `maximumNumberNsz` predicts. -/
theorem maximumNumberNsz_eq_ok {x y : FScalar ty} (h : eq x y = true → x = y) :
    maximumNumberNsz x y =
      .ok (if x.isNaN then (if y.isNaN then .nan else y) else if y.isNaN then x
           else if lt x y then y else x) := by
  unfold maximumNumberNsz
  cases hx : x.isNaN <;> cases hy : y.isNaN <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rw [partialCmp_of_not_nan hx hy]
  have hlt : lt x y = decide (x.key < y.key) := by
    rw [Bool.eq_iff_iff, lt_iff]; simp [hx, hy]
  rw [hlt]
  rcases Int.lt_trichotomy x.key y.key with hk | hk | hk
  · simp [compare_lt_iff_lt.mpr hk, hk]
  · have := h (eq_iff.mpr ⟨hx, hy, hk⟩); subst this
    simp [choose]
  · simp [compare_gt_iff_gt.mpr hk, Int.not_lt.mpr (Int.le_of_lt hk)]

@[step]
theorem minimumNumberNsz.spec (x y : FScalar ty) (h : eq x y = true → x = y) :
    (minimumNumberNsz x y).toResult ⦃ r => r = if x.isNaN then (if y.isNaN then .nan else y)
      else if y.isNaN then x else if lt y x then y else x ⦄ :=
  Outcome.toResult_spec (minimumNumberNsz_eq_ok h)

@[step]
theorem maximumNumberNsz.spec (x y : FScalar ty) (h : eq x y = true → x = y) :
    (maximumNumberNsz x y).toResult ⦃ r => r = if x.isNaN then (if y.isNaN then .nan else y)
      else if y.isNaN then x else if lt x y then y else x ⦄ :=
  Outcome.toResult_spec (maximumNumberNsz_eq_ok h)

/-- The two zeros are IEEE-equal and different: the one tie `min` and `max` leave open. -/
private theorem zeros_tie (s : Bool) :
    partialCmp (bits (IEEEFloat.zero s) : FScalar ty) (bits (IEEEFloat.zero !s)) = some .eq ∧
      (bits (IEEEFloat.zero !s) : FScalar ty) ≠ bits (IEEEFloat.zero s) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [partialCmp_of_not_nan (by rw [isNaN_bits]; exact IEEEFloat.zero_isNaN s)
      (by rw [isNaN_bits]; exact IEEEFloat.zero_isNaN !s)]
    simp [key, IEEEFloat.orderKey_zero]
  · have := congrArg (fun x : FScalar ty => x.toCore.sign) h
    cases s <;> simp at this

/-- On `+0.0` and `-0.0` (in either order) `min` makes no prediction. -/
theorem minimumNumberNsz_zeros (s : Bool) :
    (minimumNumberNsz (bits (IEEEFloat.zero s)) (bits (IEEEFloat.zero !s) : FScalar ty)).toResult
      = .fail .nondeterministic := by
  obtain ⟨hc, hne⟩ := zeros_tie (ty := ty) s
  simp only [minimumNumberNsz, isNaN_bits, IEEEFloat.zero_isNaN, Bool.false_eq_true, ↓reduceIte, hc]
  apply choose_ne; simpa using hne

theorem maximumNumberNsz_zeros (s : Bool) :
    (maximumNumberNsz (bits (IEEEFloat.zero s)) (bits (IEEEFloat.zero !s) : FScalar ty)).toResult
      = .fail .nondeterministic := by
  obtain ⟨hc, hne⟩ := zeros_tie (ty := ty) s
  simp only [maximumNumberNsz, isNaN_bits, IEEEFloat.zero_isNaN, Bool.false_eq_true, ↓reduceIte, hc]
  apply choose_ne; simpa using hne

/-! ## Panics and undefined behaviour -/

theorem clamp_eq_ok {x lo hi : FScalar ty} (h : le lo hi = true) :
    clamp x lo hi = .ok (if gt (if lt x lo then lo else x) hi then hi else (if lt x lo then lo else x)) := by
  simp [clamp, h]

@[step]
theorem clamp.spec (x lo hi : FScalar ty) (h : le lo hi = true) :
    (clamp x lo hi).toResult ⦃ r =>
      r = if gt (if lt x lo then lo else x) hi then hi else (if lt x lo then lo else x) ⦄ :=
  Outcome.toResult_spec (clamp_eq_ok h)

/-- `clamp` panics on unordered bounds (`lo > hi`, or a NaN bound). -/
theorem clamp_panic {x lo hi : FScalar ty} (h : le lo hi = false) :
    (clamp x lo hi).toResult = .fail .panic := by
  simp [clamp, h]; rfl

@[step]
theorem toIntUnchecked.spec (lo hi : Int) (x : FScalar ty) (h : toIntUnchecked lo hi x ≠ .undef) :
    (toIntUnchecked lo hi x).toResult ⦃ z => z = toIntSat lo hi x ⦄ :=
  Outcome.toResult_spec (toIntUnchecked_eq_ok h)

theorem toIntUnchecked_undef {lo hi : Int} {x : FScalar ty} (h : toIntUnchecked lo hi x = .undef) :
    (toIntUnchecked lo hi x).toResult = .fail .undef := by
  rw [h]; rfl

/-! ## `to_int_unchecked` at a machine integer type -/

theorem toUScalarOutcome_eq_ok (ity : UScalarTy) {x : FScalar ty}
    (h : toIntUnchecked (intBounds false ity.numBits).1 (intBounds false ity.numBits).2 x ≠ .undef) :
    toUScalarOutcome ity x = .ok (toUScalarSat ity x) := by
  simp only [toUScalarOutcome, toUScalarSat, toIntUnchecked_eq_ok h]; rfl

theorem toIScalarOutcome_eq_ok (ity : IScalarTy) {x : FScalar ty}
    (h : toIntUnchecked (intBounds true ity.numBits).1 (intBounds true ity.numBits).2 x ≠ .undef) :
    toIScalarOutcome ity x = .ok (toIScalarSat ity x) := by
  simp only [toIScalarOutcome, toIScalarSat, toIntUnchecked_eq_ok h]; rfl

@[step]
theorem toUScalarOutcome.spec (ity : UScalarTy) (x : FScalar ty)
    (h : toIntUnchecked (intBounds false ity.numBits).1 (intBounds false ity.numBits).2 x ≠ .undef) :
    (toUScalarOutcome ity x).toResult ⦃ r => r = toUScalarSat ity x ⦄ :=
  Outcome.toResult_spec (toUScalarOutcome_eq_ok ity h)

@[step]
theorem toIScalarOutcome.spec (ity : IScalarTy) (x : FScalar ty)
    (h : toIntUnchecked (intBounds true ity.numBits).1 (intBounds true ity.numBits).2 x ≠ .undef) :
    (toIScalarOutcome ity x).toResult ⦃ r => r = toIScalarSat ity x ⦄ :=
  Outcome.toResult_spec (toIScalarOutcome_eq_ok ity h)

theorem toUScalarOutcome_undef (ity : UScalarTy) {x : FScalar ty}
    (h : toIntUnchecked (intBounds false ity.numBits).1 (intBounds false ity.numBits).2 x = .undef) :
    (toUScalarOutcome ity x).toResult = .fail .undef := by
  simp only [toUScalarOutcome, h]; rfl

theorem toIScalarOutcome_undef (ity : IScalarTy) {x : FScalar ty}
    (h : toIntUnchecked (intBounds true ity.numBits).1 (intBounds true ity.numBits).2 x = .undef) :
    (toIScalarOutcome ity x).toResult = .fail .undef := by
  simp only [toIScalarOutcome, h]; rfl

end FScalar

end Aeneas.Std
