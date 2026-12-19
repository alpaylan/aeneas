module
public import Aeneas.Std.Float.CRSpec.Ival
public import Aeneas.Std.Float.CR.Ziv
public import Aeneas.Std.Float.Spec.Round
@[expose] public section

/-!
# Rounding an enclosure gives the correctly rounded value

- `locate_spec`: a located value found by `locate p I` *denotes every real of `I`*, with the
  guard bits `roundLocated` needs.
- `roundEnclosure_eq`: if every enclosure contains `v`, a value produced by `roundEnclosure` is
  `roundReal .rne v`, which `Spec/Correct.lean` proves to be the correctly rounded value of `v`
  (`roundReal_nearest`, `roundReal_nearest_inf`, `roundReal_rne_tie`).
-/

namespace Aeneas.Std.IEEE.CR

open Ival

/-- Between two reals with the same location `below` or `above` in the same unit, every real has
that location. -/
theorem locates_between {loc : Loc} {n : ℕ} {a b t : ℝ} (hloc : loc = .below ∨ loc = .above)
    (ha : loc.Locates n a) (hb : loc.Locates n b) (h1 : a ≤ t) (h2 : t ≤ b) : loc.Locates n t := by
  rcases hloc with rfl | rfl <;> simp only [Loc.Locates] at * <;>
    exact ⟨by linarith [ha.1], by linarith [hb.2]⟩

theorem two_pow_le_of_le_log2 {A k : ℕ} (hA : 0 < A) (hk : k ≤ Nat.log2 A) : 2 ^ k ≤ A :=
  le_trans (Nat.pow_le_pow_right (by norm_num) hk) (Nat.log2_self_le hA.ne')

theorem locateMag_spec {p : ℕ} {s : Bool} {A B : ℕ} {ex : ℤ} {l : Located}
    (h : locateMag p s A B ex = some l) (hA : 0 < A) :
    l.sign = s ∧ 0 < l.mant ∧ l.Guarded p ∧
      ∀ t : ℝ, (A : ℝ) ≤ t → t ≤ B → l.loc.Locates l.mant (t * 2 ^ ex / 2 ^ l.ex) := by
  unfold locateMag at h
  generalize hk : fastLog2 A - (p + 1) = k at h
  dsimp only at h
  split_ifs at h with hc
  cases h
  obtain ⟨hn, hl, hcase⟩ := hc
  have LA := shiftLoc_locates (loc := .exact) (n := A) (t := (A : ℝ)) rfl k
  have LB := shiftLoc_locates (loc := .exact) (n := B) (t := (B : ℝ)) rfl k
  rw [← hn, ← hl] at LB
  have hkle : k ≤ Nat.log2 A := by rw [← hk, fastLog2_eq]; omega
  have hpk : (2 : ℝ) ^ k ≤ A := by exact_mod_cast two_pow_le_of_le_log2 hA hkle
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hfl := LA.floor
  refine ⟨rfl, ?_, ?_, ?_⟩
  · -- the integer part of `A / 2^k ≥ 1` is positive
    show 0 < (shiftLoc A k .exact).1
    rw [← hfl]
    exact Nat.floor_pos.mpr ((one_le_div hpos).mpr hpk)
  · -- guard bits: exact when `k = 0`; otherwise `A / 2^k ≥ 2^(p+1)`
    by_cases hk0 : k = 0
    · left
      subst hk0
      simp [shiftLoc]
    · right
      show 2 ^ (p + 1) ≤ (shiftLoc A k .exact).1
      rw [← hfl]
      apply Nat.le_floor
      rw [le_div_iff₀ hpos]
      have : 2 ^ (p + 1) * 2 ^ k ≤ A := by
        rw [← Nat.pow_add]
        exact two_pow_le_of_le_log2 hA (by rw [fastLog2_eq] at hk; omega)
      exact_mod_cast this
  · intro t ht1 ht2
    show (shiftLoc A k .exact).2.Locates (shiftLoc A k .exact).1 (t * 2 ^ ex / 2 ^ (ex + (k : ℤ)))
    have hscale : t * 2 ^ ex / 2 ^ (ex + (k : ℤ)) = t / 2 ^ k := by
      rw [zpow_add₀ (by norm_num), zpow_natCast]; field_simp
    rw [hscale]
    rcases hcase with hAB | hcase
    · subst hAB
      have : t = A := le_antisymm ht2 ht1
      rw [this]; exact LA
    · exact locates_between hcase LA LB (div_le_div_of_nonneg_right ht1 hpos.le)
        (div_le_div_of_nonneg_right ht2 hpos.le)

/-- **`locate` is sound**: the located value it finds denotes every real of the interval. -/
theorem locate_spec {p : ℕ} {I : Ival} {l : Located} (h : locate p I = some l) {v : ℝ}
    (hv : I.Contains v) : l.Denotes v ∧ l.Guarded p := by
  have pe := two_zpow_pos I.ex
  unfold locate at h
  obtain ⟨h1, h2⟩ := hv
  split_ifs at h with hlo hhi
  · obtain ⟨hs, hm, hg, hloc⟩ := locateMag_spec h (by omega)
    have hloR : (0 : ℝ) < I.lo := by exact_mod_cast hlo
    have hvpos : 0 < v := lt_of_lt_of_le (by positivity) h1
    refine ⟨⟨hvpos.ne', by rw [hs]; simp [not_lt.mpr hvpos.le], hm, ?_⟩, hg⟩
    have := hloc (v / 2 ^ I.ex) ?_ ?_
    · rwa [div_mul_cancel₀ _ pe.ne', ← abs_of_pos hvpos] at this
    · rw [le_div_iff₀ pe]
      have : ((I.lo.toNat : ℕ) : ℝ) = I.lo := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [this]; exact h1
    · rw [div_le_iff₀ pe]
      have hhi0 : 0 ≤ I.hi := by
        have : (0 : ℝ) ≤ I.hi * 2 ^ I.ex := by linarith
        have := nonneg_of_mul_nonneg_left this pe
        exact_mod_cast this
      have : ((I.hi.toNat : ℕ) : ℝ) = I.hi := by exact_mod_cast Int.toNat_of_nonneg hhi0
      rw [this]; exact h2
  · obtain ⟨hs, hm, hg, hloc⟩ := locateMag_spec h (by omega)
    have hhiR : (I.hi : ℝ) < 0 := by exact_mod_cast hhi
    have hvneg : v < 0 := lt_of_le_of_lt h2 (mul_neg_of_neg_of_pos hhiR pe)
    refine ⟨⟨hvneg.ne, by rw [hs]; simp [hvneg], hm, ?_⟩, hg⟩
    have := hloc (-v / 2 ^ I.ex) ?_ ?_
    · rwa [div_mul_cancel₀ _ pe.ne', ← abs_of_neg hvneg] at this
    · rw [le_div_iff₀ pe]
      have : (((-I.hi).toNat : ℕ) : ℝ) = -I.hi := by
        have := Int.toNat_of_nonneg (show 0 ≤ -I.hi by omega); exact_mod_cast this
      rw [this]; linarith
    · rw [div_le_iff₀ pe]
      have hlo0 : 0 ≤ -I.lo := by
        have : I.lo ≤ I.hi := by
          have : (I.lo : ℝ) * 2 ^ I.ex ≤ I.hi * 2 ^ I.ex := le_trans h1 h2
          exact_mod_cast le_of_mul_le_mul_right this pe
        omega
      have : (((-I.lo).toNat : ℕ) : ℝ) = -I.lo := by
        have := Int.toNat_of_nonneg hlo0; exact_mod_cast this
      rw [this]; linarith

/-- Every enclosure the loop may try contains `v`. -/
def Encloses (enclose : ℕ → Option Ival) (v : ℝ) : Prop :=
  ∀ prec I, enclose prec = some I → I.Contains v

theorem ziv_spec {p : ℕ} {enclose : ℕ → Option Ival} {v : ℝ} (henc : Encloses enclose v) :
    ∀ fuel prec l, ziv p enclose fuel prec = some l → l.Denotes v ∧ l.Guarded p
  | 0, _, _, h => by simp [ziv] at h
  | fuel + 1, prec, l, h => by
    unfold ziv at h
    cases hI : enclose prec with
    | none => simp only [hI, Option.bind_none] at h; exact ziv_spec henc fuel _ l h
    | some I =>
      cases hl : locate p I with
      | none => simp only [hI, hl, Option.bind_some] at h; exact ziv_spec henc fuel _ l h
      | some l' =>
        simp only [hI, hl, Option.bind_some, Option.some.injEq] at h
        subst h
        exact locate_spec hl (henc prec I hI)

/-- **A value produced from enclosures of `v` is the correctly rounded value of `v`.** -/
theorem roundEnclosure_eq {e m : ℕ} {mode : Mode} {enclose : ℕ → Option Ival} {v : ℝ}
    (henc : Encloses enclose v) {y : IEEEFloat e m}
    (h : roundEnclosure (e := e) (m := m) mode enclose = .ok y) :
    y = IEEEFloat.roundReal mode v := by
  unfold roundEnclosure at h
  split at h
  · next l hl =>
    cases h
    obtain ⟨hd, hg⟩ := ziv_spec henc _ _ l hl
    exact IEEEFloat.roundLocated_eq mode hd hg
  · cases h

end Aeneas.Std.IEEE.CR
