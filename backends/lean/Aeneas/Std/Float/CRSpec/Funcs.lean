module
public import Aeneas.Std.Float.CRSpec.Ziv
public import Aeneas.Std.Float.CRSpec.Trig
public import Aeneas.Std.Float.CRSpec.Atan
public import Aeneas.Std.Float.CRSpec.Hypot
public import Aeneas.Std.Float.CR.Instance
public import Aeneas.Std.Float.Spec.Exact
@[expose] public section

/-!
# The reference functions are correctly rounded

For each function `f` of `CR/Funcs.lean`, `fSpec` is its specification over the reals, case by
case as IEEE 754 / C99 Annex F state it: the special operands give their special results, and
otherwise the result is `roundReal mode` of the real function's value; for `.rne` that is the
correctly rounded value (`Spec/Correct.lean`: `roundReal_nearest`, `roundReal_nearest_inf`, `roundReal_rne_tie`).

**`f_spec : f mode x = .ok y → y = fSpec mode x`.** A produced value is correct; `exhausted`
makes no claim (and the campaigns measure that it does not happen). For Rust values and for the instance:
`LibmCR.f_spec` and `correctlyRounded_f`. The functions are `sin`, `cos`, `tan`, `atan2`, `atan`
and `hypot`.
-/

namespace Aeneas.Std.IEEE.CR

open IEEEFloat Real

variable {e m : ℕ}

theorem decode_num_toReal {x : IEEEFloat e m} {l : Located} (hd : x.decode = .num l) :
    x.toReal = (zOf l : ℝ) * 2 ^ l.ex := by
  unfold IEEEFloat.toReal; rw [hd]
  simp [Located.toReal, zOf, Ext.signed_cast]

theorem decode_num_mant {x : IEEEFloat e m} {l : Located} (hd : x.decode = .num l) : 0 < l.mant := by
  unfold IEEEFloat.decode at hd
  dsimp only at hd
  split_ifs at hd with h1 h2 h3 h4 <;> cases hd
  · exact Nat.pos_of_ne_zero h4
  · exact Nat.add_pos_left (Nat.two_pow_pos m) _

theorem zOf_ne_zero {l : Located} (h : 0 < l.mant) : zOf l ≠ 0 := by
  unfold zOf Ext.signed; split <;> omega

/-! ## sin and cos -/

noncomputable def sinSpec (mode : Mode) (x : IEEEFloat e m) : IEEEFloat e m :=
  match x.decode with
  | .nan | .inf _ => qnan
  | .zero s => zero s
  | .num _ => roundReal mode (Real.sin x.toReal)

noncomputable def cosSpec (mode : Mode) (x : IEEEFloat e m) : IEEEFloat e m :=
  match x.decode with
  | .nan | .inf _ => qnan
  | .zero _ => ofInt .rne 1
  | .num _ => roundReal mode (Real.cos x.toReal)

theorem sin_spec {mode : Mode} {x y : IEEEFloat e m} (h : CR.sin mode x = .ok y) :
    y = sinSpec mode x := by
  unfold CR.sin at h; unfold sinSpec
  cases hd : x.decode <;> simp only [hd, Rounded.ok.injEq] at h ⊢ <;> try exact h.symm
  next l =>
    rw [decode_num_toReal hd]
    exact roundEnclosure_eq (fun prec I hI => trigEnclose_spec .sin _ _ prec hI) h

theorem cos_spec {mode : Mode} {x y : IEEEFloat e m} (h : CR.cos mode x = .ok y) :
    y = cosSpec mode x := by
  unfold CR.cos at h; unfold cosSpec
  cases hd : x.decode <;> simp only [hd, Rounded.ok.injEq] at h ⊢ <;> try exact h.symm
  next l =>
    rw [decode_num_toReal hd]
    exact roundEnclosure_eq (fun prec I hI => trigEnclose_spec .cos _ _ prec hI) h

noncomputable def tanSpec (mode : Mode) (x : IEEEFloat e m) : IEEEFloat e m :=
  match x.decode with
  | .nan | .inf _ => qnan
  | .zero s => zero s
  | .num _ => roundReal mode (Real.tan x.toReal)

theorem tan_spec {mode : Mode} {x y : IEEEFloat e m} (h : CR.tan mode x = .ok y) :
    y = tanSpec mode x := by
  unfold CR.tan at h; unfold tanSpec
  cases hd : x.decode <;> simp only [hd, Rounded.ok.injEq] at h ⊢ <;> try exact h.symm
  next l =>
    rw [decode_num_toReal hd]
    exact roundEnclosure_eq (fun prec I hI => tanEnclose_spec _ _ prec hI) h

/-! ## atan2 and atan -/

/-- `±c · π/4`, rounded in `mode`. -/
noncomputable def piQ (mode : Mode) (s : Bool) (c : ℕ) : IEEEFloat e m :=
  roundReal mode ((if s then -1 else 1) * (c * π / 4))

theorem piQuartersR_eq {mode : Mode} {s : Bool} {c : ℕ} {r : IEEEFloat e m}
    (h : piQuartersR mode s c = .ok r) : r = piQ mode s c :=
  roundEnclosure_eq (fun prec _ hI => piQuarters_spec s c prec hI) h

/-- `atan2` as C99 F.9.1.4 specifies it, with `atan2R` on finite nonzero arguments. -/
noncomputable def atan2Spec (mode : Mode) (y x : IEEEFloat e m) : IEEEFloat e m :=
  match y.decode, x.decode with
  | .nan, _ | _, .nan => qnan
  | .zero sy, .zero sx | .zero sy, .inf sx => if sx then piQ mode sy 4 else zero sy
  | .zero sy, .num lx => if lx.sign then piQ mode sy 4 else zero sy
  | .inf sy, .inf sx => piQ mode sy (if sx then 3 else 1)
  | .inf sy, _ => piQ mode sy 2
  | .num ly, .inf sx => if sx then piQ mode ly.sign 4 else zero ly.sign
  | .num ly, .zero _ => piQ mode ly.sign 2
  | .num _, .num _ => roundReal mode (atan2R y.toReal x.toReal)

theorem atan2_spec {mode : Mode} {y x r : IEEEFloat e m} (h : CR.atan2 mode y x = .ok r) :
    r = atan2Spec mode y x := by
  unfold CR.atan2 at h; unfold atan2Spec
  cases hy : y.decode <;> cases hx : x.decode <;> simp only [hy, hx] at h ⊢ <;>
    (try split_ifs at h ⊢) <;>
    first
      | exact piQuartersR_eq h
      | exact (Rounded.ok.inj h).symm
      | skip
  -- both finite and nonzero
  next ly lx =>
    rw [decode_num_toReal hy, decode_num_toReal hx]
    exact roundEnclosure_eq (fun prec I hI => atan2Enclose_spec _ _ _ _
      (zOf_ne_zero (decode_num_mant hy)) (zOf_ne_zero (decode_num_mant hx)) prec hI) h

/-- `atan` (C99 F.9.1.3): `atan ±0 = ±0`, `atan ±∞ = ±π/2`. -/
noncomputable def atanSpec (mode : Mode) (x : IEEEFloat e m) : IEEEFloat e m :=
  match x.decode with
  | .nan => qnan
  | .zero s => zero s
  | .inf s => piQ mode s 2
  | .num _ => roundReal mode (arctan x.toReal)

/-- How `1.0` decodes in a format: `2^m · 2^-m`. True for every Rust format (`one_decode_*`). -/
def OneDecodes (e m : ℕ) : Prop :=
  (ofInt .rne 1 : IEEEFloat e m).decode = .num ⟨false, 2 ^ m, -(m : ℤ), .exact⟩

theorem one_decode_f16 : OneDecodes 5 10 := by unfold OneDecodes; decide +kernel
theorem one_decode_f32 : OneDecodes 8 23 := by unfold OneDecodes; decide +kernel
theorem one_decode_f64 : OneDecodes 11 52 := by unfold OneDecodes; decide +kernel
theorem one_decode_f128 : OneDecodes 15 112 := by unfold OneDecodes; decide +kernel

theorem atan_spec (hone : OneDecodes e m) {mode : Mode} {x y : IEEEFloat e m}
    (h : CR.atan mode x = .ok y) : y = atanSpec mode x := by
  have h2 := atan2_spec h
  have hone_real : (ofInt .rne 1 : IEEEFloat e m).toReal = 1 := by
    rw [decode_num_toReal hone]; simp [zOf, Ext.signed]
  unfold atan2Spec at h2; unfold atanSpec
  rw [hone] at h2
  cases hd : x.decode <;> simp only [hd] at h2 ⊢ <;> try exact h2
  next l => rw [h2, hone_real, atan2R, if_pos one_pos, div_one]

/-! ## hypot -/

/-- `hypot` as C99 F.9.4.3 specifies it, with `√(x² + y²)` rounded once on finite nonzero
arguments. -/
noncomputable def hypotSpec (mode : Mode) (x y : IEEEFloat e m) : IEEEFloat e m :=
  match x.decode, y.decode with
  | .inf _, _ | _, .inf _ => inf false
  | .nan, _ | _, .nan => qnan
  | .zero _, _ => y.abs
  | .num _, .zero _ => x.abs
  | .num _, .num _ => roundReal mode (Real.sqrt (x.toReal ^ 2 + y.toReal ^ 2))

theorem hypot_spec {mode : Mode} {x y r : IEEEFloat e m} (h : CR.hypot mode x y = .ok r) :
    r = hypotSpec mode x y := by
  unfold CR.hypot at h; unfold hypotSpec
  cases hx : x.decode <;> cases hy : y.decode <;> simp only [hx, hy, Rounded.ok.injEq] at h ⊢ <;>
    try exact h.symm
  next lx ly =>
    rw [decode_num_toReal hx, decode_num_toReal hy]
    exact roundEnclosure_eq (hypotEnclose_spec _ _ _ _) h

end Aeneas.Std.IEEE.CR

/-! ## On Rust values, and for the instance -/

namespace Aeneas.Std.LibmCR

open IEEE

variable {ty : FScalarTy}

theorem lift1_spec {f : IEEEFloat ty.e ty.m → CR.Rounded (IEEEFloat ty.e ty.m)}
    {spec : IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m} (hf : ∀ x y, f x = .ok y → y = spec x)
    {x y : FScalar ty} (h : lift1 f x = .ok y) : y = FScalar.ofCore (spec x.toCore) := by
  unfold lift1 at h
  cases hc : f x.toCore <;> simp only [hc, CR.Rounded.map, reduceCtorEq, CR.Rounded.ok.injEq] at h
  next y' => rw [← h, hf _ _ hc]

theorem lift2_spec {f : IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m → CR.Rounded (IEEEFloat ty.e ty.m)}
    {spec : IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m}
    (hf : ∀ x y r, f x y = .ok r → r = spec x y)
    {x y r : FScalar ty} (h : lift2 f x y = .ok r) : r = FScalar.ofCore (spec x.toCore y.toCore) := by
  unfold lift2 at h
  cases hc : f x.toCore y.toCore <;> simp only [hc, CR.Rounded.map, reduceCtorEq, CR.Rounded.ok.injEq] at h
  next r' => rw [← h, hf _ _ _ hc]

theorem sin_spec {x y : FScalar ty} (h : sin x = .ok y) :
    y = FScalar.ofCore (CR.sinSpec .rne x.toCore) :=
  lift1_spec (f := CR.sin .rne) (spec := CR.sinSpec .rne) (fun _ _ hx => CR.sin_spec hx) h

theorem cos_spec {x y : FScalar ty} (h : cos x = .ok y) :
    y = FScalar.ofCore (CR.cosSpec .rne x.toCore) :=
  lift1_spec (f := CR.cos .rne) (spec := CR.cosSpec .rne) (fun _ _ hx => CR.cos_spec hx) h

theorem tan_spec {x y : FScalar ty} (h : tan x = .ok y) :
    y = FScalar.ofCore (CR.tanSpec .rne x.toCore) :=
  lift1_spec (f := CR.tan .rne) (spec := CR.tanSpec .rne) (fun _ _ hx => CR.tan_spec hx) h

theorem atan2_spec {y x r : FScalar ty} (h : atan2 y x = .ok r) :
    r = FScalar.ofCore (CR.atan2Spec .rne y.toCore x.toCore) :=
  lift2_spec (f := CR.atan2 .rne) (spec := CR.atan2Spec .rne) (fun _ _ _ hx => CR.atan2_spec hx) h

theorem hypot_spec {x y r : FScalar ty} (h : hypot x y = .ok r) :
    r = FScalar.ofCore (CR.hypotSpec .rne x.toCore y.toCore) :=
  lift2_spec (f := CR.hypot .rne) (spec := CR.hypotSpec .rne) (fun _ _ _ hx => CR.hypot_spec hx) h

/-- `1.0` decodes as expected in every Rust format. -/
theorem oneDecodes (ty : FScalarTy) : CR.OneDecodes ty.e ty.m := by
  cases ty
  · exact CR.one_decode_f16
  · exact CR.one_decode_f32
  · exact CR.one_decode_f64
  · exact CR.one_decode_f128

theorem atan_spec {x y : FScalar ty} (h : atan x = .ok y) :
    y = FScalar.ofCore (CR.atanSpec .rne x.toCore) :=
  lift1_spec (f := CR.atan .rne) (spec := CR.atanSpec .rne) 
    (fun _ _ hx => CR.atan_spec (oneDecodes ty) hx) h

/-- The reference *decided* the call: its outcome is a value. Closed instances are decided by
the kernel (`decide +kernel`, or `float_eval`). -/
abbrev Decided {α : Type} (r : CR.Rounded α) : Prop := r.isOk = true

theorem ok_of_decided {α : Type} {r : CR.Rounded α} (h : Decided r) : ∃ a, r = .ok a := by
  cases r <;> simp_all [Decided, CR.Rounded.isOk]

end Aeneas.Std.LibmCR

namespace Aeneas.Std

open IEEE LibmCR

variable {ty : FScalarTy}

/-! `Libm.correctlyRounded` is correctly rounded wherever the reference decided the call. -/

theorem correctlyRounded_sin {x : FScalar ty} (h : Decided (LibmCR.sin x)) :
    Libm.sin (self := Libm.correctlyRounded) x = FScalar.ofCore (CR.sinSpec .rne x.toCore) := by
  obtain ⟨a, ha⟩ := ok_of_decided h
  show (LibmCR.sin x).getD .nan = _
  rw [ha]; exact LibmCR.sin_spec ha

theorem correctlyRounded_cos {x : FScalar ty} (h : Decided (LibmCR.cos x)) :
    Libm.cos (self := Libm.correctlyRounded) x = FScalar.ofCore (CR.cosSpec .rne x.toCore) := by
  obtain ⟨a, ha⟩ := ok_of_decided h
  show (LibmCR.cos x).getD .nan = _
  rw [ha]; exact LibmCR.cos_spec ha

theorem correctlyRounded_tan {x : FScalar ty} (h : Decided (LibmCR.tan x)) :
    Libm.tan (self := Libm.correctlyRounded) x = FScalar.ofCore (CR.tanSpec .rne x.toCore) := by
  obtain ⟨a, ha⟩ := ok_of_decided h
  show (LibmCR.tan x).getD .nan = _
  rw [ha]; exact LibmCR.tan_spec ha

theorem correctlyRounded_atan {x : FScalar ty} (h : Decided (LibmCR.atan x)) :
    Libm.atan (self := Libm.correctlyRounded) x = FScalar.ofCore (CR.atanSpec .rne x.toCore) := by
  obtain ⟨a, ha⟩ := ok_of_decided h
  show (LibmCR.atan x).getD .nan = _
  rw [ha]; exact LibmCR.atan_spec ha

theorem correctlyRounded_atan2 {y x : FScalar ty} (h : Decided (LibmCR.atan2 y x)) :
    Libm.atan2 (self := Libm.correctlyRounded) y x =
      FScalar.ofCore (CR.atan2Spec .rne y.toCore x.toCore) := by
  obtain ⟨a, ha⟩ := ok_of_decided h
  show (LibmCR.atan2 y x).getD .nan = _
  rw [ha]; exact LibmCR.atan2_spec ha

theorem correctlyRounded_hypot {x y : FScalar ty} (h : Decided (LibmCR.hypot x y)) :
    Libm.hypot (self := Libm.correctlyRounded) x y =
      FScalar.ofCore (CR.hypotSpec .rne x.toCore y.toCore) := by
  obtain ⟨a, ha⟩ := ok_of_decided h
  show (LibmCR.hypot x y).getD .nan = _
  rw [ha]; exact LibmCR.hypot_spec ha

end Aeneas.Std
