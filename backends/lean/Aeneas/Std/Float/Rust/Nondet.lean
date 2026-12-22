module
@[expose] public section

/-!
# Outcomes the model may not predict, and the one choice combinator (DESIGN.md §4.2, D7)

Most float operations are pure functions in the model. A few cannot be:
- *escape* operations (class E) read the bits of an arithmetic NaN, which Rust chooses per
  execution (`to_bits`, `is_sign_*`, `total_cmp`, `copysign(_, nan)`);
- *choice* operations (class D) are documented to return one of several candidates
  nondeterministically (`min`/`max` on `+0.0` and `-0.0`);
- a few operations panic (`clamp` with bad bounds) or have undefined behaviour
  (`to_int_unchecked` out of range).

They return an `Outcome`. `Outcome.nondet` means "the model makes no prediction": it is never
evidence that two executions agree (DESIGN.md D8). The Aeneas glue (`Rust/Result.lean`) maps an
`Outcome` into `Result`, with `nondet` becoming `fail Error.nondeterministic`.
-/

namespace Aeneas.Std

/-- The outcome of a Rust operation. -/
inductive Outcome (α : Type u) where
  /-- The operation returns this value in every execution. -/
  | ok (a : α)
  /-- The operation panics in every execution. -/
  | panic
  /-- The operation has undefined behaviour. -/
  | undef
  /-- Rust leaves the result to a nondeterministic choice that the model does not resolve. -/
  | nondet
deriving DecidableEq, Repr

namespace Outcome

def bind {α β} : Outcome α → (α → Outcome β) → Outcome β
  | .ok a, f => f a
  | .panic, _ => .panic
  | .undef, _ => .undef
  | .nondet, _ => .nondet

instance : Monad Outcome where
  pure := .ok
  bind := bind

/-- An optional value, with `none` meaning that the model makes no prediction. -/
def ofOption {α} : Option α → Outcome α
  | some a => .ok a
  | none => .nondet

end Outcome

/-- **The choice combinator.** Rust may return any of the candidates `c :: cs`. The model
predicts a result exactly when all candidates are equal; otherwise the choice is observable and
the outcome is `nondet`. This is sound by construction: it predicts a value only when every
allowed behaviour produces it. -/
def choose {α} [DecidableEq α] (c : α) (cs : List α) : Outcome α :=
  if cs.all (· = c) then .ok c else .nondet

/-- `choose` is sound: when it predicts a value, every candidate is that value. -/
theorem choose_ok {α} [DecidableEq α] {c : α} {cs : List α} {a : α} (h : choose c cs = .ok a) :
    ∀ x ∈ c :: cs, x = a := by
  unfold choose at h
  split at h
  · next hall =>
    cases h
    intro x hx
    cases hx with
    | head => rfl
    | tail _ hx => simpa using List.all_eq_true.mp hall x hx
  · cases h

/-- `choose` of equal candidates predicts their value. -/
theorem choose_same {α} [DecidableEq α] (c : α) (n : Nat) : choose c (List.replicate n c) = .ok c := by
  simp [choose]

end Aeneas.Std
