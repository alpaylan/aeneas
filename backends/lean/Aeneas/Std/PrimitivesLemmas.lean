module
public import Aeneas.Std.Primitives
public meta import Aeneas.Tactic.Step.Init
public meta import Aeneas.Tactic.Conv.Bvify.Init
public section

namespace Aeneas.Std

open Result WP

@[step]
theorem massert_spec (b : Prop) [Decidable b] (h : b) :
  massert b ⦃ _ => b ⦄ := by
  simp [massert, *]

@[simp, step_pre_simps, bvify]
theorem massert_ok (b : Prop) [Decidable b] : massert b = ok () ↔ b := by
  grind [massert, fail_not_ok]

@[simp, step_pre_simps, bvify]
theorem spec_massert (b : Prop) [Decidable b] : Std.WP.spec (massert b) P ↔ (b ∧ P ()) := by
  simp [massert]
  split <;> simp <;> grind

@[simp, global_simps] theorem massert_True : massert True = ok () := by simp [massert]
@[simp, global_simps] theorem massert_False : massert False = fail .assertionFailure := by simp [massert]

@[step]
theorem massert_with_spec (e : Error) (b : Prop) [Decidable b] (h : b) :
  massert_with e b ⦃ _ => b ⦄ := by
  simp [massert_with, *]

@[simp, step_pre_simps, bvify]
theorem massert_with_ok (e : Error) (b : Prop) [Decidable b] : massert_with e b = ok () ↔ b := by
  grind [massert_with, fail_not_ok]

@[simp, step_pre_simps, bvify]
theorem spec_massert_with (e : Error) (b : Prop) [Decidable b] :
    Std.WP.spec (massert_with e b) P ↔ (b ∧ P ()) := by
  simp [massert_with]
  split <;> simp <;> grind

@[simp, global_simps] theorem massert_with_True (e : Error) : massert_with e True = ok () := by
  simp [massert_with]
@[simp, global_simps] theorem massert_with_False (e : Error) : massert_with e False = fail e := by
  simp [massert_with]

end Aeneas.Std
