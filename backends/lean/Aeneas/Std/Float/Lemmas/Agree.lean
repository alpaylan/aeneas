module
public import Aeneas.Std.Float.Rust.Result
@[expose] public section

/-!
# Agreement `≐`: what a claim about float results may conclude (DESIGN.md §4.4, D8)

`r₁ ≐ r₂` holds when both results return the same value, or both fail with the same
*determined* error; a `nondeterministic` (or `undef`) failure agrees with nothing. The one fact
everything else follows from is `agree_iff`: **agreement is equality of determined results**.

From it:
- `≐` is symmetric and transitive, and reflexive exactly on determined results
  (`agree_self_iff`);
- it is a congruence for `bind` (`Agree.bind`) and `map` (`Agree.map`), and `Det` is preserved by
  `bind` (`Det.bind`): a claim about a program follows from claims about its parts;
- it transports along equalities (`Agree.of_eq`, `Agree.congr_left`, …);
- for pure results (`ok`, `lift`, so every pure float operation) it is plain equality
  (`ok_agree_ok`, `lift_agree_lift`);
- for the outcomes of the Rust float layer, `o.toResult` is determined exactly when the model
  predicts `o` (`Outcome.toResult_det_iff`): that is, `o` is not `undef` or `nondet`.
-/

namespace Aeneas.Std

open Result

namespace Result

variable {α β : Type _}

/-- **Agreement is equality of determined results.** -/
theorem agree_iff {r₁ r₂ : Result α} : r₁ ≐ r₂ ↔ r₁ = r₂ ∧ r₁.Det := by
  constructor
  · rintro (⟨v, h1, h2⟩ | ⟨e, he, h1, h2⟩)
    · exact ⟨h1.trans h2.symm, .inl ⟨v, h1⟩⟩
    · exact ⟨h1.trans h2.symm, .inr ⟨e, he, h1⟩⟩
  · rintro ⟨rfl, ⟨v, h⟩ | ⟨e, he, h⟩⟩
    · exact .inl ⟨v, h, h⟩
    · exact .inr ⟨e, he, h, h⟩

theorem Agree.eq {r₁ r₂ : Result α} (h : r₁ ≐ r₂) : r₁ = r₂ := (agree_iff.mp h).1

/-- `≐` is reflexive exactly on determined results. -/
theorem agree_self_iff {r : Result α} : r ≐ r ↔ r.Det := by simp [agree_iff]

theorem Det.agree {r : Result α} (h : r.Det) : r ≐ r := agree_self_iff.mpr h

theorem Agree.trans {r₁ r₂ r₃ : Result α} (h₁ : r₁ ≐ r₂) (h₂ : r₂ ≐ r₃) : r₁ ≐ r₃ := by
  rw [agree_iff] at *
  exact ⟨h₁.1.trans h₂.1, h₁.2⟩

/-- Transport: equal results agree when they are determined. -/
theorem Agree.of_eq {r₁ r₂ : Result α} (h : r₁ = r₂) (hd : r₂.Det) : r₁ ≐ r₂ :=
  agree_iff.mpr ⟨h, h ▸ hd⟩

theorem Agree.congr_left {r₁ r₁' r₂ : Result α} (h : r₁ = r₁') (ha : r₁' ≐ r₂) : r₁ ≐ r₂ :=
  h ▸ ha

theorem Agree.congr_right {r₁ r₂ r₂' : Result α} (h : r₂ = r₂') (ha : r₁ ≐ r₂') : r₁ ≐ r₂ :=
  h ▸ ha

/-! ## Pure results -/

theorem ok_det (v : α) : (ok v : Result α).Det := .inl ⟨v, rfl⟩

@[simp] theorem ok_agree_ok {a b : α} : (ok a : Result α) ≐ ok b ↔ a = b := by
  simp [agree_iff, ok_det]

/-- Pure operations (`lift`, the form Aeneas gives pure library calls) agree when their values
are equal. Every pure float operation is such a call. -/
@[simp] theorem lift_agree_lift {a b : α} : lift a ≐ lift b ↔ a = b := ok_agree_ok

theorem fail_det_iff {e : Error} : (fail e : Result α).Det ↔ e.Determined := by
  constructor
  · rintro (⟨v, h⟩ | ⟨e', he', h⟩)
    · exact absurd h fail_not_ok
    · rw [fail.injEq] at h; exact h ▸ he'
  · intro h; exact .inr ⟨e, h, rfl⟩

@[simp] theorem fail_agree_iff {e : Error} {r : Result α} : fail e ≐ r ↔ e.Determined ∧ r = fail e := by
  rw [agree_iff, fail_det_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩

theorem panic_determined : Error.panic.Determined := ⟨nofun, nofun⟩

theorem div_not_det : ¬ (div : Result α).Det := by
  rintro (⟨v, h⟩ | ⟨e, -, h⟩)
  · exact div_not_ok h
  · exact div_not_fail h

/-! ## Congruence through `bind` and `map` -/

/-- `Det` is preserved by `bind`. -/
theorem Det.bind {r : Result α} {f : α → Result β} (hr : r.Det)
    (hf : ∀ v, r = ok v → (f v).Det) : (Std.bind r f).Det := by
  rcases hr with ⟨v, rfl⟩ | ⟨e, he, rfl⟩
  · rw [bind_ok]; exact hf v rfl
  · rw [bind_fail]; exact .inr ⟨e, he, rfl⟩

/-- **`≐` is a congruence for `bind`**: agreeing first steps, followed by agreeing continuations
on the value they return, agree. -/
theorem Agree.bind {r₁ r₂ : Result α} {f g : α → Result β} (hr : r₁ ≐ r₂)
    (hfg : ∀ v, r₁ = ok v → f v ≐ g v) : Std.bind r₁ f ≐ Std.bind r₂ g := by
  obtain ⟨rfl, hd⟩ := agree_iff.mp hr
  rcases hd with ⟨v, rfl⟩ | ⟨e, he, rfl⟩
  · rw [bind_ok, bind_ok]; exact hfg v rfl
  · rw [bind_fail, bind_fail]; exact .inr ⟨e, he, rfl, rfl⟩

/-- The same continuation after agreeing first steps. -/
theorem Agree.bind_same {r₁ r₂ : Result α} {f : α → Result β} (hr : r₁ ≐ r₂)
    (hf : ∀ v, r₁ = ok v → (f v).Det) : Std.bind r₁ f ≐ Std.bind r₂ f :=
  hr.bind fun v hv => (hf v hv).agree

theorem Agree.map {r₁ r₂ : Result α} {f g : α → β} (hr : r₁ ≐ r₂)
    (hfg : ∀ v, r₁ = ok v → f v = g v) : f <$> r₁ ≐ g <$> r₂ :=
  hr.bind fun v hv => ok_agree_ok.mpr (hfg v hv)

end Result

/-! ## The outcomes of the Rust float layer -/

namespace Outcome

variable {α : Type _}

@[simp] theorem toResult_panic : (Outcome.panic : Outcome α).toResult = .fail .panic := rfl
@[simp] theorem toResult_undef : (Outcome.undef : Outcome α).toResult = .fail .undef := rfl

/-- `o.toResult` is determined exactly when the model predicts `o`: it is not `undef` and not
`nondet`. -/
theorem toResult_det_iff {o : Outcome α} : o.toResult.Det ↔ o ≠ .undef ∧ o ≠ .nondet := by
  cases o <;> simp [Result.ok_det, Result.fail_det_iff, Error.Determined]

/-- Two outcomes' results agree exactly when they are the same prediction. -/
theorem toResult_agree_iff {o o' : Outcome α} :
    o.toResult ≐ o'.toResult ↔ o = o' ∧ o ≠ .undef ∧ o ≠ .nondet := by
  rw [Result.agree_iff, toResult_det_iff]
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨?_, hd⟩
    cases o <;> cases o' <;> simp_all [toResult, Result.fail.injEq]
  · rintro ⟨rfl, hd⟩; exact ⟨rfl, hd⟩

/-- `bind` of outcomes is `bind` of results. -/
@[simp] theorem toResult_bind {β : Type _} (o : Outcome α) (f : α → Outcome β) :
    (o.bind f).toResult = Std.bind o.toResult (fun a => (f a).toResult) := by
  cases o <;> simp [bind, toResult]

/-- `map` of outcomes is `map` of results. -/
@[simp] theorem toResult_map {β : Type _} (o : Outcome α) (f : α → β) :
    (f <$> o).toResult = f <$> o.toResult := by
  cases o <;> simp [Functor.map, bind, toResult, Std.bind_ok]

end Outcome

/-- `Result.choose` is determined exactly when every candidate equals the first one. -/
theorem Result.choose_det_iff {α : Type _} [DecidableEq α] {c : α} {cs : List α} :
    (Result.choose c cs).Det ↔ cs.all (· = c) := by
  unfold Result.choose Std.choose
  split
  · next h => simpa [Outcome.toResult, Result.ok_det] using h
  · next h => simpa [Outcome.toResult, Result.fail_det_iff, Error.Determined] using h

end Aeneas.Std
