module
public import Aeneas.Std.Primitives
public import Aeneas.Std.Float.Rust
@[expose] public section

/-!
# The Rust float layer in Aeneas's `Result` monad

The float semantics (`Aeneas.Std.Float.Rust`) is pure; its few non-functional operations return
an `Outcome`. This file lifts an `Outcome` into `Result` (DESIGN.md §4.2, Q1):
`nondet ↦ fail Error.nondeterministic`, `undef ↦ fail Error.undef`, `panic ↦ fail Error.panic`.

It also defines what a claim about such results may conclude (DESIGN.md D8,
`PROVE_PROMPT-AMEND.md`): two results *agree* (`r₁ ≐ r₂`) only when both return the same value,
or both fail with the same *determined* error. Two `nondeterministic` (or `undef`) failures do
not agree: they are no prediction at all.
-/

namespace Aeneas.Std

namespace Outcome

/-- An outcome as an Aeneas result. -/
def toResult {α} : Outcome α → Result α
  | .ok a => .ok a
  | .panic => .fail .panic
  | .undef => .fail .undef
  | .nondet => .fail .nondeterministic

@[simp] theorem toResult_ok {α} (a : α) : (Outcome.ok a).toResult = .ok a := rfl
@[simp] theorem toResult_nondet {α} : (Outcome.nondet : Outcome α).toResult = .fail .nondeterministic := rfl

end Outcome

/-- `choose` in `Result` (DESIGN.md D7): the common value of the candidates, or
`fail nondeterministic` when they differ. -/
def Result.choose {α} [DecidableEq α] (c : α) (cs : List α) : Result α := (Std.choose c cs).toResult

/-- An error that is a prediction about every execution: not `undef`, not `nondeterministic`. -/
def Error.Determined (e : Error) : Prop := e ≠ .undef ∧ e ≠ .nondeterministic

/-- `r₁ ≐ r₂`: both return the same value, or both fail with the same *determined* error. -/
def Result.Agree {α} (r₁ r₂ : Result α) : Prop :=
  (∃ v, r₁ = .ok v ∧ r₂ = .ok v) ∨ (∃ e, e.Determined ∧ r₁ = .fail e ∧ r₂ = .fail e)

/-- The model predicts this outcome for every real execution. -/
def Result.Det {α} (r : Result α) : Prop :=
  (∃ v, r = .ok v) ∨ (∃ e, e.Determined ∧ r = .fail e)

@[inherit_doc] scoped infix:50 " ≐ " => Result.Agree

theorem Result.Agree.symm {α} {r₁ r₂ : Result α} (h : r₁ ≐ r₂) : r₂ ≐ r₁ := by
  rcases h with ⟨v, h1, h2⟩ | ⟨e, he, h1, h2⟩
  · exact .inl ⟨v, h2, h1⟩
  · exact .inr ⟨e, he, h2, h1⟩

/-- Agreeing results are determined. -/
theorem Result.Agree.det {α} {r₁ r₂ : Result α} (h : r₁ ≐ r₂) : r₁.Det := by
  rcases h with ⟨v, h1, -⟩ | ⟨e, he, h1, -⟩
  · exact .inl ⟨v, h1⟩
  · exact .inr ⟨e, he, h1⟩

/-- A `nondeterministic` failure agrees with nothing, itself included. -/
theorem Result.not_agree_nondeterministic {α} (r : Result α) :
    ¬ (Result.fail .nondeterministic ≐ r) := by
  rintro (⟨v, h1, -⟩ | ⟨e, he, h1, -⟩)
  · exact fail_not_ok h1
  · rw [Result.fail.injEq] at h1; exact he.2 h1.symm

/-- The same for `undef`. -/
theorem Result.not_agree_undef {α} (r : Result α) : ¬ (Result.fail .undef ≐ r) := by
  rintro (⟨v, h1, -⟩ | ⟨e, he, h1, -⟩)
  · exact fail_not_ok h1
  · rw [Result.fail.injEq] at h1; exact he.1 h1.symm

/-- A determined value agrees with itself. -/
theorem Result.agree_ok {α} (v : α) : Result.ok v ≐ Result.ok v := .inl ⟨v, rfl, rfl⟩

end Aeneas.Std
