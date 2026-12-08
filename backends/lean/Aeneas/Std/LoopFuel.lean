module
public import Aeneas.Std.Primitives
@[expose] public section

/-!
# Evaluating `loop` with fuel (DESIGN.md §7.6)

Aeneas extracts Rust loops to `loop body x`, a `partial_fixpoint`. To evaluate a loop on concrete
inputs (a witness), unroll it a bounded number of times: `loopFuel body n x` runs at most `n`
iterations and returns `div` when the fuel runs out. It is structural recursion on `n`, so `simp`
(or `rw [loopFuel]`) unfolds it one iteration at a time, and the closed float leaves of each
iteration are closed by `float_eval`.

`loop_eq_loopFuel`: whenever the unrolling does not run out of fuel, it *is* the loop. It is
proved once, for every body, from `loop`'s fixpoint equation. The realfix proofs carried a
per-project version of this (`EvalCore.loop_eval`); this is the library form.

Typical use, for a witness `loop body x = ok v`:
```
have h : loopFuel body 64 x = ok v := by simp [loopFuel, …]; float_eval
exact loop_of_fuel h
```
-/

namespace Aeneas.Std

open Result

/-- `loop body x`, unrolled at most `n` times; `div` when the fuel runs out. -/
def loopFuel {α : Type u} {β : Type v} (body : α → Result (ControlFlow α β)) : Nat → α → Result β
  | 0, _ => .div
  | n + 1, x => bind (body x) fun r =>
    match r with
    | .cont y => loopFuel body n y
    | .done y => .ok y

/-- A `fail` short-circuits any continuation: its continuation domain is empty. -/
private theorem bind_vis_congr {α : Type u} {β : Type v} (i : RustEffect.Input)
    (k : RustEffect.Output i → Result α) (f g : α → Result β) :
    bind (Result.vis i k) f = bind (Result.vis i k) g := by
  cases i
  rw [bind_vis, bind_vis]
  congr
  funext o
  exact o.elim

/-- **`loop_of_fuel`**, general form: an unrolling that does not run out of fuel is the loop. -/
theorem loop_eq_loopFuel {α : Type u} {β : Type v} (body : α → Result (ControlFlow α β)) :
    ∀ (n : Nat) (x : α), loopFuel body n x ≠ .div → loop body x = loopFuel body n x := by
  intro n
  induction n with
  | zero => intro x h; exact absurd rfl h
  | succ n ih =>
    intro x h
    rw [loop]
    simp only [loopFuel] at h ⊢
    cases hb : body x using Result.cases with
    | ret r =>
      rw [hb, bind_ok] at h
      rw [bind_ok, bind_ok]
      cases r with
      | cont y => exact ih y h
      | done y => rfl
    | vis i k => exact bind_vis_congr i k _ _
    | div => rw [hb, bind_div] at h; exact absurd rfl h

/-- `loop_of_fuel`: if `n` unrollings return `ok v`, the loop returns `ok v`. -/
theorem loop_of_fuel {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)} {n : Nat}
    {x : α} {v : β} (h : loopFuel body n x = .ok v) : loop body x = .ok v := by
  rw [loop_eq_loopFuel body n x (by rw [h]; exact ok_not_div)]; exact h

/-- The same for a failure: if `n` unrollings fail with `e`, the loop fails with `e`. -/
theorem loop_of_fuel_fail {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)}
    {n : Nat} {x : α} {e : Error} (h : loopFuel body n x = .fail e) : loop body x = .fail e := by
  rw [loop_eq_loopFuel body n x (by rw [h]; exact fail_not_div)]; exact h

/-- More fuel does not change an unrolling that did not run out. -/
theorem loopFuel_mono {α : Type u} {β : Type v} (body : α → Result (ControlFlow α β))
    {n n' : Nat} {x : α} (h : loopFuel body n x ≠ .div) (hn : n ≤ n') :
    loopFuel body n' x = loopFuel body n x := by
  have h' : loopFuel body n' x ≠ .div := by
    induction n generalizing n' x with
    | zero => exact absurd rfl h
    | succ n ih =>
      obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
      simp only [loopFuel] at h ⊢
      cases hb : body x using Result.cases with
      | ret r =>
        rw [hb, bind_ok] at h; rw [bind_ok]
        cases r with
        | cont y => exact ih h (by omega)
        | done y => exact ok_not_div
      | vis i k => rw [hb] at h; rwa [bind_vis_congr i k _ (fun r => match r with
          | .cont y => loopFuel body n y
          | .done y => .ok y)]
      | div => rw [hb, bind_div] at h; exact absurd rfl h
  rw [← loop_eq_loopFuel body n' x h', loop_eq_loopFuel body n x h]

end Aeneas.Std
