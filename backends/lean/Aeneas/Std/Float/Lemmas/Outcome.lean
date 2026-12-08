module
public import Aeneas.Std.Float.Lemmas.Cmp
public import Aeneas.Std.Float.Lemmas.Casts
@[expose] public section

/-!
# When the model predicts: the domains of the class D and E operations (lemma library A)

The operations that return an `Outcome` (DESIGN.md §4.2) predict a value only on part of their
inputs. `Outcome.isOk` says that the model predicts a value; the `*_isOk_iff` lemmas give the
exact domain of every such operation, and the remaining lemmas give the predicted value. Off the
domain the outcome is `nondet` (a choice Rust leaves open), `undef` or `panic`, and the lemmas say
which.

| operation | class | predicts a value exactly when |
|---|---|---|
| `copysign x y` | E | `x` is `nan`, or `y` is not |
| `min`, `max` | D | not both non-NaN, IEEE-equal and different (i.e. not `{+0.0, -0.0}`) |
| `clamp x lo hi` | panic | `lo <= hi` |
| `toBits`, `to_*_bytes`, `is_sign_*` | E | `x` is not `nan` |
| `totalCmp x y` | E | neither is `nan` |
| `toIntUnchecked` | G | the truncation is a finite integer in range |
-/

namespace Aeneas.Std

namespace Outcome

/-- The model predicts a value. -/
def isOk {α} : Outcome α → Bool
  | .ok _ => true
  | _ => false

theorem isOk_iff {α} {o : Outcome α} : o.isOk = true ↔ ∃ a, o = .ok a := by
  cases o <;> simp [isOk]

@[simp] theorem isOk_ok {α} (a : α) : (Outcome.ok a).isOk = true := rfl
@[simp] theorem isOk_nondet {α} : (Outcome.nondet : Outcome α).isOk = false := rfl
@[simp] theorem isOk_undef {α} : (Outcome.undef : Outcome α).isOk = false := rfl
@[simp] theorem isOk_panic {α} : (Outcome.panic : Outcome α).isOk = false := rfl

@[simp] theorem isOk_map {α β} (f : α → β) (o : Outcome α) : (f <$> o).isOk = o.isOk := by
  cases o <;> rfl

theorem map_eq_ok {α β} {f : α → β} {o : Outcome α} {b : β} :
    f <$> o = .ok b ↔ ∃ a, o = .ok a ∧ f a = b := by
  cases o <;> simp [Functor.map, bind, Outcome.bind]

theorem bind_isOk_iff {α β} {o : Outcome α} {f : α → Outcome β} :
    (o.bind f).isOk = true ↔ ∃ a, o = .ok a ∧ (f a).isOk = true := by
  cases o <;> simp [Outcome.bind]

theorem ofOption_isOk_iff {α} {o : Option α} : (Outcome.ofOption o).isOk = true ↔ o.isSome := by
  cases o <;> simp [ofOption]

theorem choose_isOk {α} [DecidableEq α] (c : α) (cs : List α) :
    (Std.choose c cs).isOk = cs.all (· = c) := by
  unfold Std.choose; split
  · simp_all; assumption
  · simp_all

end Outcome

/-- `choose` predicts a value exactly when all candidates agree. -/
theorem choose_isOk_iff {α} [DecidableEq α] {c : α} {cs : List α} :
    (choose c cs).isOk = true ↔ ∀ x ∈ cs, x = c := by
  rw [Outcome.choose_isOk]; simp

namespace FScalar

open IEEE

variable {ty : FScalarTy}

/-! ## `copysign` (class E) -/

theorem copysign_isOk_iff {x y : FScalar ty} : (copysign x y).isOk = true ↔ x = .nan ∨ y ≠ .nan := by
  cases x <;> cases y <;> simp [copysign_nan_left, copysign_bits, copysign_bits_nan]

/-! ## Class E reads of the bits -/

@[simp] theorem toBits_bits (x : IEEEFloat ty.e ty.m) : toBits (.bits x) = .ok x.toNat := rfl
@[simp] theorem toBits_nan : toBits (.nan : FScalar ty) = .nondet := rfl

theorem toBits_isOk_iff {x : FScalar ty} : (toBits x).isOk = true ↔ x ≠ .nan := by cases x <;> simp

theorem toLeBytes_isOk_iff {x : FScalar ty} : (toLeBytes x).isOk = true ↔ x ≠ .nan := by
  simp [toLeBytes, toBits_isOk_iff]
theorem toBeBytes_isOk_iff {x : FScalar ty} : (toBeBytes x).isOk = true ↔ x ≠ .nan := by
  simp [toBeBytes, toBits_isOk_iff]
theorem toNeBytes_isOk_iff {x : FScalar ty} : (toNeBytes x).isOk = true ↔ x ≠ .nan := toLeBytes_isOk_iff

@[simp] theorem isSignNegative_bits (x : IEEEFloat ty.e ty.m) : isSignNegative (.bits x) = .ok x.sign := rfl
@[simp] theorem isSignPositive_bits (x : IEEEFloat ty.e ty.m) : isSignPositive (.bits x) = .ok !x.sign := rfl

theorem isSignNegative_isOk_iff {x : FScalar ty} : (isSignNegative x).isOk = true ↔ x ≠ .nan := by
  cases x <;> simp [isSignNegative]
theorem isSignPositive_isOk_iff {x : FScalar ty} : (isSignPositive x).isOk = true ↔ x ≠ .nan := by
  simp [isSignPositive, isSignNegative_isOk_iff]

theorem totalCmp_isOk_iff {x y : FScalar ty} : (totalCmp x y).isOk = true ↔ x ≠ .nan ∧ y ≠ .nan := by
  cases x <;> cases y <;> simp [totalCmp]

/-! ## `min` and `max` (class D) -/

theorem min_of_isNaN_left {x : FScalar ty} (hx : x.isNaN = true) (y : FScalar ty) :
    min x y = .ok (if y.isNaN then .nan else y) := by simp [min, minimumNumberNsz, hx]

theorem min_of_isNaN_right {x y : FScalar ty} (hx : x.isNaN = false) (hy : y.isNaN = true) :
    min x y = .ok x := by simp [min, minimumNumberNsz, hx, hy]

theorem min_of_lt {x y : FScalar ty} (h : lt x y = true) : min x y = .ok x := by
  obtain ⟨hx, hy, -⟩ := lt_iff.1 h
  simp [min, minimumNumberNsz, hx, hy, (lt_iff_partialCmp.1 h)]

theorem min_of_gt {x y : FScalar ty} (h : lt y x = true) : min x y = .ok y := by
  obtain ⟨hy, hx, -⟩ := lt_iff.1 h
  rw [← gt_iff_lt] at h
  simp [min, minimumNumberNsz, hx, hy, (gt_iff_partialCmp.1 h)]

theorem max_of_isNaN_left {x : FScalar ty} (hx : x.isNaN = true) (y : FScalar ty) :
    max x y = .ok (if y.isNaN then .nan else y) := by simp [max, maximumNumberNsz, hx]

theorem max_of_isNaN_right {x y : FScalar ty} (hx : x.isNaN = false) (hy : y.isNaN = true) :
    max x y = .ok x := by simp [max, maximumNumberNsz, hx, hy]

theorem max_of_gt {x y : FScalar ty} (h : lt y x = true) : max x y = .ok x := by
  obtain ⟨hy, hx, -⟩ := lt_iff.1 h
  rw [← gt_iff_lt] at h
  simp [max, maximumNumberNsz, hx, hy, (gt_iff_partialCmp.1 h)]

theorem max_of_lt {x y : FScalar ty} (h : lt x y = true) : max x y = .ok y := by
  obtain ⟨hx, hy, -⟩ := lt_iff.1 h
  simp [max, maximumNumberNsz, hx, hy, (lt_iff_partialCmp.1 h)]

/-- IEEE-equal non-NaN operands: Rust may return either, so the model predicts a value exactly
when they are the same value. -/
theorem min_of_eq {x y : FScalar ty} (h : eq x y = true) : min x y = choose x [y] := by
  obtain ⟨hx, hy, -⟩ := eq_iff.1 h
  simp [min, minimumNumberNsz, hx, hy, (eq_iff_partialCmp.1 h)]

theorem max_of_eq {x y : FScalar ty} (h : eq x y = true) : max x y = choose x [y] := by
  obtain ⟨hx, hy, -⟩ := eq_iff.1 h
  simp [max, maximumNumberNsz, hx, hy, (eq_iff_partialCmp.1 h)]

private theorem choose_pair_isOk {x y : FScalar ty} : (choose x [y]).isOk = true ↔ x = y := by
  rw [Outcome.choose_isOk]; simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
  exact ⟨Eq.symm, Eq.symm⟩

/-- **`min` predicts a value unless its operands are IEEE-equal and different** (`+0.0` and
`-0.0`, the only such pair). -/
theorem min_isOk_iff {x y : FScalar ty} :
    (min x y).isOk = true ↔ ¬ (eq x y = true ∧ x ≠ y) := by
  by_cases hx : x.isNaN
  · simp [min_of_isNaN_left hx, eq_of_isNaN_left hx]
  by_cases hy : y.isNaN
  · simp [min_of_isNaN_right (by simpa using hx) hy, eq_of_isNaN_right x hy]
  simp only [Bool.not_eq_true] at hx hy
  rcases trichotomy hx hy with h | h | h
  · simp [min_of_lt h, show eq x y = false from by
      rw [Bool.eq_false_iff]; intro h'; obtain ⟨-, -, a⟩ := eq_iff.1 h'; obtain ⟨-, -, b⟩ := lt_iff.1 h; omega]
  · rw [min_of_eq h, choose_pair_isOk]; simp [h]
  · simp [min_of_gt h, show eq x y = false from by
      rw [Bool.eq_false_iff]; intro h'; obtain ⟨-, -, a⟩ := eq_iff.1 h'; obtain ⟨-, -, b⟩ := lt_iff.1 h; omega]

theorem max_isOk_iff {x y : FScalar ty} :
    (max x y).isOk = true ↔ ¬ (eq x y = true ∧ x ≠ y) := by
  by_cases hx : x.isNaN
  · simp [max_of_isNaN_left hx, eq_of_isNaN_left hx]
  by_cases hy : y.isNaN
  · simp [max_of_isNaN_right (by simpa using hx) hy, eq_of_isNaN_right x hy]
  simp only [Bool.not_eq_true] at hx hy
  rcases trichotomy hx hy with h | h | h
  · simp [max_of_lt h, show eq x y = false from by
      rw [Bool.eq_false_iff]; intro h'; obtain ⟨-, -, a⟩ := eq_iff.1 h'; obtain ⟨-, -, b⟩ := lt_iff.1 h; omega]
  · rw [max_of_eq h, choose_pair_isOk]; simp [h]
  · simp [max_of_gt h, show eq x y = false from by
      rw [Bool.eq_false_iff]; intro h'; obtain ⟨-, -, a⟩ := eq_iff.1 h'; obtain ⟨-, -, b⟩ := lt_iff.1 h; omega]

theorem minimumNumberNsz_isOk_iff {x y : FScalar ty} :
    (minimumNumberNsz x y).isOk = true ↔ ¬ (eq x y = true ∧ x ≠ y) := min_isOk_iff

theorem maximumNumberNsz_isOk_iff {x y : FScalar ty} :
    (maximumNumberNsz x y).isOk = true ↔ ¬ (eq x y = true ∧ x ≠ y) := max_isOk_iff

theorem min_self {x : FScalar ty} (hx : x.isNaN = false) : min x x = .ok x := by
  rw [min_of_eq (by rw [eq_self, hx]; rfl)]; simp [choose]

theorem max_self {x : FScalar ty} (hx : x.isNaN = false) : max x x = .ok x := by
  rw [max_of_eq (by rw [eq_self, hx]; rfl)]; simp [choose]

/-! ## `clamp` (panics on bad bounds) -/

theorem clamp_of_not_le {x lo hi : FScalar ty} (h : le lo hi = false) : clamp x lo hi = .panic := by
  simp [clamp, h]

theorem clamp_of_le {x lo hi : FScalar ty} (h : le lo hi = true) :
    clamp x lo hi = .ok (let x := if lt x lo then lo else x; if gt x hi then hi else x) := by
  simp [clamp, h]

theorem clamp_isOk_iff {x lo hi : FScalar ty} : (clamp x lo hi).isOk = true ↔ le lo hi = true := by
  cases h : le lo hi
  · simp [clamp_of_not_le h]
  · simp [clamp_of_le h]

/-! ## `to_int_unchecked` (class G) -/

theorem toIntUnchecked_isOk_iff {lo hi : Int} {x : FScalar ty} :
    (toIntUnchecked lo hi x).isOk = true ↔
      ∃ z, IEEEFloat.toInt .rtz x.toCore = .int z ∧ lo ≤ z ∧ z ≤ hi := by
  rw [Outcome.isOk_iff]; simp only [toIntUnchecked_eq_ok_iff]

theorem toUScalarOutcome_isOk_iff {ity : UScalarTy} {x : FScalar ty} :
    (toUScalarOutcome ity x).isOk = true ↔ (toIntUnchecked 0 (UScalar.max ity) x).isOk = true := by
  simp [toUScalarOutcome, intBounds_UScalar]

theorem toIScalarOutcome_isOk_iff {ity : IScalarTy} {x : FScalar ty} :
    (toIScalarOutcome ity x).isOk = true ↔
      (toIntUnchecked (IScalar.min ity) (IScalar.max ity) x).isOk = true := by
  simp [toIScalarOutcome, intBounds_IScalar]

end FScalar
end Aeneas.Std
