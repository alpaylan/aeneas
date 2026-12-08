module
public import Aeneas.Std.WP
@[expose] public section

/-!
# `loop_of_fuel`: evaluating Aeneas loops by structural recursion (DESIGN.md §7.6)

Aeneas's `loop` is a `partial_fixpoint`, which the kernel cannot unfold. `loopFuel n body x` is
the same loop unrolled at most `n` times, by structural recursion on `n`; out of fuel it
diverges (`div`), so it never claims a result the loop does not have. Proved once:

- `loop_of_fuel`: if the fuel-bounded unrolling returns `ok v`, so does `loop`;
- `loop_spec_of_fuel`: any `spec` of the unrolling (total correctness) is a spec of `loop`;
- `loop_of_reducesTo`: the kernel-evaluable form, `(loopFuel n body x).reducesTo v = true`,
  which `decide +kernel` or `float_eval` decide for closed loops.

These are not float-specific; they lift the per-project `EvalCore.loop_eval` lemmas of the
realfix proofs into the library.
-/

namespace Aeneas.Std

open Result WP

/-- A total-correctness spec is a successful result satisfying the post-condition. -/
theorem spec_iff_exists_ok {α : Type u} {r : Result α} {P : α → Prop} :
    r ⦃ P ⦄ ↔ ∃ v, r = ok v ∧ P v := by
  constructor
  · intro h
    cases hm : r.match with
    | ok a => rw [Result.match.isOk.1 hm] at h ⊢; exact ⟨a, rfl, (spec_ok a).1 h⟩
    | div => rw [Result.match.isDiv.1 hm] at h; exact (spec_div.1 h).elim
    | vis e k => rw [Result.match.isVis.1 hm] at h; exact ((spec_vis e k).1 h).elim
  · rintro ⟨v, rfl, hv⟩; exact (spec_ok v).2 hv

theorem Result.eq_ok_of_reducesTo {β : Type v} [BEq β] [LawfulBEq β] {r : Result β} {v : β}
    (h : r.reducesTo v = true) : r = ok v := by
  unfold Result.reducesTo at h
  split at h
  · rename_i x hx; rw [Result.match.isOk.1 hx, beq_iff_eq.1 h]
  · cases h

/-- `loop body x`, unrolled at most `fuel` times. -/
def loopFuel {α : Type u} {β : Type v} (body : α → Result (ControlFlow α β)) : Nat → α → Result β
  | 0, _ => .div
  | n + 1, x => bind (body x) fun r =>
    match r with
    | .cont x => loopFuel body n x
    | .done y => ok y

/-- A spec of `bind m k` gives a result of `m`, and the spec of the continuation there. -/
theorem spec_bind_inv {α : Type u} {β : Type v} {m : Result α} {k : α → Result β} {P : β → Prop}
    (h : (bind m k) ⦃ P ⦄) : ∃ a, m = ok a ∧ (k a) ⦃ P ⦄ := by
  cases hm : m.match with
  | ok a => rw [Result.match.isOk.1 hm] at h ⊢; rw [bind_ok] at h; exact ⟨a, rfl, h⟩
  | div => rw [Result.match.isDiv.1 hm, bind_div] at h; exact (spec_div.1 h).elim
  | vis e k' => rw [Result.match.isVis.1 hm, bind_vis] at h; exact ((spec_vis _ _).1 h).elim

/-- **The unrolling's specs are the loop's.** -/
theorem loop_spec_of_fuel {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)}
    {P : β → Prop} : ∀ (n : Nat) (x : α), loopFuel body n x ⦃ P ⦄ → loop body x ⦃ P ⦄
  | 0, x, h => by simp only [loopFuel] at h; exact (spec_div.1 h).elim
  | n + 1, x, h => by
    unfold loopFuel at h
    obtain ⟨r, hr, hk⟩ := spec_bind_inv h
    unfold loop
    rw [hr, bind_ok]
    cases r with
    | cont x' => exact loop_spec_of_fuel n x' hk
    | done y => exact hk

/-- **`loop_of_fuel`**: a result of the fuel-bounded unrolling is the loop's result. -/
theorem loop_of_fuel {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)} {n : Nat}
    {x : α} {v : β} (h : loopFuel body n x = ok v) : loop body x = ok v := by
  have hs : loopFuel body n x ⦃ fun y => y = v ⦄ := by rw [h, spec_ok]
  have := loop_spec_of_fuel n x hs
  obtain ⟨w, hw, rfl⟩ := spec_iff_exists_ok.1 this
  exact hw

/-- The kernel-evaluable form. -/
theorem loop_of_reducesTo {α : Type u} {β : Type v} [BEq β] [LawfulBEq β]
    {body : α → Result (ControlFlow α β)} {n : Nat} {x : α} {v : β}
    (h : (loopFuel body n x).reducesTo v = true) : loop body x = ok v :=
  loop_of_fuel (Result.eq_ok_of_reducesTo h)

end Aeneas.Std
