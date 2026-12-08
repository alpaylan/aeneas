module
public import Aeneas.Std.Float.Rust.Result
public import Aeneas.Std.Float.Witness.Loop
public import Aeneas.Std.Float.Lemmas.Outcome
@[expose] public section

/-!
# Lemmas about agreement `≐` (DESIGN.md §4.4, D8)

`r₁ ≐ r₂` holds when both results are the same value or the same *determined* error; a
`nondeterministic` or `undef` failure agrees with nothing. The lemmas here are what a claim
`Sb x ≐ Sf x` is proved with:

- **from specs**: `agree_of_spec` turns two `step` proofs whose post-conditions pin the same value
  into agreement, and `Det.of_spec` says a spec'd result is determined. This is the bridge from
  `step` + `float_eval` to `≐` claims.
- **structure**: `≐` is symmetric and transitive, reflexive exactly on determined results
  (`agree_self_iff`), and equality on determined results (`agree_iff_eq`).
- **congruence**: through `bind` (`Agree.bind`), and for pure operations (`agree_ok_iff`,
  `Agree.map`): pure float operations of equal arguments agree.
- **outcomes**: two lifted outcomes agree exactly when both predict the same value or both panic
  (`toResult_agree_iff`), so `nondet` and `undef` never give agreement.
-/

namespace Aeneas.Std

open Result WP

variable {α β : Type}

/-! ## From specs -/

/-- A result with a (total-correctness) spec is determined: it returns a value. -/
theorem Result.Det.of_spec {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) : r.Det := by
  obtain ⟨v, hv, -⟩ := spec_iff_exists_ok.1 h
  exact .inl ⟨v, hv⟩

/-- **Two specs that pin the same value give agreement.** -/
theorem agree_of_spec {r₁ r₂ : Result α} {P₁ P₂ : α → Prop} (h₁ : r₁ ⦃ P₁ ⦄) (h₂ : r₂ ⦃ P₂ ⦄)
    (h : ∀ a b, P₁ a → P₂ b → a = b) : r₁ ≐ r₂ := by
  obtain ⟨a, ha, pa⟩ := spec_iff_exists_ok.1 h₁
  obtain ⟨b, hb, pb⟩ := spec_iff_exists_ok.1 h₂
  exact .inl ⟨a, ha, by rw [hb, h a b pa pb]⟩

/-- The common case: both specs say "the result is `v`". -/
theorem agree_of_spec_eq {r₁ r₂ : Result α} {v : α} (h₁ : r₁ ⦃ z => z = v ⦄) (h₂ : r₂ ⦃ z => z = v ⦄) :
    r₁ ≐ r₂ :=
  agree_of_spec h₁ h₂ fun _ _ ha hb => ha.trans hb.symm

/-! ## Structure -/

theorem Result.Agree.trans {r₁ r₂ r₃ : Result α} (h₁ : r₁ ≐ r₂) (h₂ : r₂ ≐ r₃) : r₁ ≐ r₃ := by
  rcases h₁ with ⟨v, h1, h2⟩ | ⟨e, he, h1, h2⟩ <;> rcases h₂ with ⟨w, h2', h3⟩ | ⟨e', he', h2', h3⟩
  · rw [h2] at h2'; exact .inl ⟨v, h1, by rw [h3, ok_injective h2'.symm]⟩
  · rw [h2] at h2'; exact absurd h2' ok_not_fail
  · rw [h2] at h2'; exact absurd h2' fail_not_ok
  · rw [h2] at h2'; exact .inr ⟨e, he, h1, by rw [h3, fail_injective h2'.symm]⟩

/-- `≐` is reflexive exactly on determined results. -/
theorem Result.agree_self_iff {r : Result α} : r ≐ r ↔ r.Det := by
  constructor
  · exact Result.Agree.det
  · rintro (⟨v, rfl⟩ | ⟨e, he, rfl⟩)
    · exact agree_ok v
    · exact .inr ⟨e, he, rfl, rfl⟩

/-- On determined results, `≐` is equality. -/
theorem Result.agree_iff_eq {r₁ r₂ : Result α} (h : r₁.Det) : r₁ ≐ r₂ ↔ r₁ = r₂ := by
  constructor
  · rintro (⟨v, h1, h2⟩ | ⟨e, -, h1, h2⟩) <;> rw [h1, h2]
  · rintro rfl; exact agree_self_iff.2 h

theorem Result.agree_ok_iff {a b : α} : (ok a : Result α) ≐ ok b ↔ a = b := by
  rw [agree_iff_eq (.inl ⟨a, rfl⟩)]; exact ⟨fun h => ok_injective h, fun h => h ▸ rfl⟩

theorem Result.agree_ok_left {a : α} {r : Result α} : (ok a : Result α) ≐ r ↔ r = ok a := by
  rw [agree_iff_eq (.inl ⟨a, rfl⟩)]; exact eq_comm

/-! ## Congruence -/

/-- **`≐` through `bind`.** -/
theorem Result.Agree.bind {r₁ r₂ : Result α} {f₁ f₂ : α → Result β} (h : r₁ ≐ r₂)
    (hf : ∀ a, r₁ = ok a → f₁ a ≐ f₂ a) : Std.bind r₁ f₁ ≐ Std.bind r₂ f₂ := by
  rcases h with ⟨v, h1, h2⟩ | ⟨e, he, h1, h2⟩
  · rw [h1, h2, bind_ok, bind_ok]; exact hf v h1
  · rw [h1, h2, bind_fail, bind_fail]; exact .inr ⟨e, he, rfl, rfl⟩

/-- The same continuation on both sides: it must be determined where it is used. -/
theorem Result.Agree.bind_right {r₁ r₂ : Result α} {f : α → Result β} (h : r₁ ≐ r₂)
    (hf : ∀ a, r₁ = ok a → (f a).Det) : Std.bind r₁ f ≐ Std.bind r₂ f :=
  h.bind fun a ha => agree_self_iff.2 (hf a ha)

/-- **Pure operations of agreeing arguments agree** (every class A/B/C float operation). -/
theorem Result.Agree.map {r₁ r₂ : Result α} (g : α → β) (h : r₁ ≐ r₂) :
    Std.bind r₁ (fun a => ok (g a)) ≐ Std.bind r₂ (fun a => ok (g a)) :=
  h.bind_right fun a _ => .inl ⟨g a, rfl⟩

theorem Result.agree_pure {a b : α} (g : α → β) (h : a = b) : (ok (g a) : Result β) ≐ ok (g b) :=
  h ▸ agree_ok (g a)

/-! ## Outcomes lifted into `Result` -/

/-- Two lifted outcomes agree exactly when both predict the same value or both panic. -/
theorem Outcome.toResult_agree_iff {o₁ o₂ : Outcome α} :
    o₁.toResult ≐ o₂.toResult ↔ (∃ a, o₁ = .ok a ∧ o₂ = .ok a) ∨ (o₁ = .panic ∧ o₂ = .panic) := by
  constructor
  · rintro (⟨v, h1, h2⟩ | ⟨e, he, h1, h2⟩)
    · left; refine ⟨v, ?_, ?_⟩
      · cases o₁ <;> simp_all [toResult, ok_injective.eq_iff]
      · cases o₂ <;> simp_all [toResult, ok_injective.eq_iff]
    · right
      cases o₁ <;> cases o₂ <;> simp_all [toResult, Error.Determined, Result.fail.injEq]
  · rintro (⟨a, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact agree_ok a
    · exact .inr ⟨.panic, by simp [Error.Determined], rfl, rfl⟩

/-- A lifted outcome that the model does not predict agrees with nothing. -/
theorem Outcome.not_agree_of_nondet {o : Outcome α} (h : o = .nondet) (r : Result α) : ¬ (o.toResult ≐ r) := by
  subst h; exact Result.not_agree_nondeterministic r

/-- A lifted outcome is determined exactly when the model predicts a value or a panic. -/
theorem Outcome.toResult_det_iff {o : Outcome α} : o.toResult.Det ↔ o.isOk = true ∨ o = .panic := by
  rw [← Result.agree_self_iff, toResult_agree_iff]
  cases o <;> simp [isOk]

end Aeneas.Std
