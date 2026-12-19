module
public import Aeneas.Std.Float.CRSpec.Funcs
public import Aeneas.Std.Float.CR.Faithful
@[expose] public section

/-!
# Robust witnesses: a finite case split over the faithful set (DESIGN.md §5.2)

A claim about code that calls libm quantifies over every `Libm`, under an accuracy hypothesis.
The one this file provides is faithfulness: `Libm.FaithfulSin ty` says that on format `ty`,
`Libm.sin x` is the rounding of `Real.sin x` down or up (`sinSpec .rdn`, `sinSpec .rup`; on
the special operands both are the exact IEEE result, so the hypothesis fixes them).

`robust_sin` (and the others) turn a check of a Boolean property on the computed faithful set,
`(faithful1 (CR.sin) x).all p = true`, into `p (Libm.sin x) = true` for every faithful
instance. The check is closed and the kernel decides it (`decide +kernel`). For a claim with
several calls the checks nest (`demo` in `tests/lean/FloatRobust.lean`): at most `2^n` leaves
for `n` calls.

This is independent of A-LIBM-DET's choice of implementation: it holds for every instance,
deterministic or not, as long as each call is faithful.
-/

namespace Aeneas.Std.LibmCR

open IEEE

variable {ty : FScalarTy}

/-- A specification of a function in every rounding mode (`CR.sinSpec` and the others). -/
abbrev Spec1 (ty : FScalarTy) := Mode → IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m

abbrev Spec2 (ty : FScalarTy) :=
  Mode → IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m

/-- `y` is a faithful result of `spec` at `x`: its rounding down or up. -/
def FaithfulAt1 (spec : Spec1 ty) (x y : FScalar ty) : Prop :=
  y = FScalar.ofCore (spec .rdn x.toCore) ∨ y = FScalar.ofCore (spec .rup x.toCore)

def FaithfulAt2 (spec : Spec2 ty) (x y r : FScalar ty) : Prop :=
  r = FScalar.ofCore (spec .rdn x.toCore y.toCore) ∨
    r = FScalar.ofCore (spec .rup x.toCore y.toCore)

/-- Every value the reference produces is the one its specification gives. -/
def Sound1 (f : Ref1 ty) (spec : Spec1 ty) : Prop :=
  ∀ mode x y, f mode x = .ok y → y = spec mode x

def Sound2 (f : Ref2 ty) (spec : Spec2 ty) : Prop :=
  ∀ mode x y r, f mode x y = .ok r → r = spec mode x y

theorem mem_faithfulOf {lo hi : CR.Rounded (IEEEFloat ty.e ty.m)} {a b : IEEEFloat ty.e ty.m}
    {y : FScalar ty} (hlo : ∀ c, lo = .ok c → c = a) (hhi : ∀ c, hi = .ok c → c = b)
    (hy : y = FScalar.ofCore a ∨ y = FScalar.ofCore b) {l : List (FScalar ty)}
    (h : faithfulOf lo hi = .ok l) : y ∈ l := by
  unfold faithfulOf at h
  split at h <;> cases h
  next c d =>
    rw [hlo c rfl, hhi d rfl]
    rcases hy with rfl | rfl <;> simp

theorem mem_faithful1 {f : Ref1 ty} {spec : Spec1 ty} (hs : Sound1 f spec) {x y : FScalar ty}
    (hy : FaithfulAt1 spec x y) {l : List (FScalar ty)} (h : faithful1 f x = .ok l) : y ∈ l :=
  mem_faithfulOf (fun _ hc => hs _ _ _ hc) (fun _ hc => hs _ _ _ hc) hy h

theorem mem_faithful2 {f : Ref2 ty} {spec : Spec2 ty} (hs : Sound2 f spec) {x y r : FScalar ty}
    (hr : FaithfulAt2 spec x y r) {l : List (FScalar ty)} (h : faithful2 f x y = .ok l) :
    r ∈ l :=
  mem_faithfulOf (fun _ hc => hs _ _ _ _ hc) (fun _ hc => hs _ _ _ _ hc) hr h

theorem of_all {l : CR.Rounded (List (FScalar ty))} {p : FScalar ty → Bool} {y : FScalar ty}
    (hmem : ∀ l', l = .ok l' → y ∈ l') (h : l.all p = true) : p y = true := by
  unfold CR.Rounded.all at h
  split at h
  · next l' => exact List.all_eq_true.mp h y (hmem l' rfl)
  · cases h

/-- **The case split.** A property checked on the faithful set holds of every faithful result. -/
theorem all_faithful1 {f : Ref1 ty} {spec : Spec1 ty} (hs : Sound1 f spec) {x y : FScalar ty}
    (hy : FaithfulAt1 spec x y) {p : FScalar ty → Bool} (h : (faithful1 f x).all p = true) :
    p y = true :=
  of_all (fun _ hl => mem_faithful1 hs hy hl) h

theorem all_faithful2 {f : Ref2 ty} {spec : Spec2 ty} (hs : Sound2 f spec) {x y r : FScalar ty}
    (hr : FaithfulAt2 spec x y r) {p : FScalar ty → Bool}
    (h : (faithful2 f x y).all p = true) : p r = true :=
  of_all (fun _ hl => mem_faithful2 hs hr hl) h

/-! The reference functions are sound in every mode (`CRSpec/Funcs.lean`). -/

theorem sin_sound : Sound1 (ty := ty) CR.sin CR.sinSpec := fun _ _ _ h => CR.sin_spec h
theorem cos_sound : Sound1 (ty := ty) CR.cos CR.cosSpec := fun _ _ _ h => CR.cos_spec h
theorem tan_sound : Sound1 (ty := ty) CR.tan CR.tanSpec := fun _ _ _ h => CR.tan_spec h
theorem atan_sound : Sound1 (ty := ty) CR.atan CR.atanSpec :=
  fun _ _ _ h => CR.atan_spec (oneDecodes ty) h
theorem atan2_sound : Sound2 (ty := ty) CR.atan2 CR.atan2Spec := fun _ _ _ _ h => CR.atan2_spec h
theorem hypot_sound : Sound2 (ty := ty) CR.hypot CR.hypotSpec := fun _ _ _ _ h => CR.hypot_spec h

end Aeneas.Std.LibmCR

namespace Aeneas.Std.Libm

open IEEE LibmCR

-- Claims quantify over every `Libm` on purpose; there is deliberately no global instance.
set_option linter.concreteInstances false

variable [Libm]

/-- The accuracy hypotheses: on format `ty`, the function is faithful. -/
def FaithfulSin (ty : FScalarTy) : Prop := ∀ x : FScalar ty, FaithfulAt1 CR.sinSpec x (sin x)
def FaithfulCos (ty : FScalarTy) : Prop := ∀ x : FScalar ty, FaithfulAt1 CR.cosSpec x (cos x)
def FaithfulTan (ty : FScalarTy) : Prop := ∀ x : FScalar ty, FaithfulAt1 CR.tanSpec x (tan x)
def FaithfulAtan (ty : FScalarTy) : Prop := ∀ x : FScalar ty, FaithfulAt1 CR.atanSpec x (atan x)
def FaithfulAtan2 (ty : FScalarTy) : Prop :=
  ∀ y x : FScalar ty, FaithfulAt2 CR.atan2Spec y x (atan2 y x)
def FaithfulHypot (ty : FScalarTy) : Prop :=
  ∀ x y : FScalar ty, FaithfulAt2 CR.hypotSpec x y (hypot x y)

variable {ty : FScalarTy}

theorem robust_sin (hf : FaithfulSin ty) {x : FScalar ty} {p : FScalar ty → Bool}
    (h : (faithful1 CR.sin x).all p = true) : p (sin x) = true :=
  all_faithful1 sin_sound (hf x) h

theorem robust_cos (hf : FaithfulCos ty) {x : FScalar ty} {p : FScalar ty → Bool}
    (h : (faithful1 CR.cos x).all p = true) : p (cos x) = true :=
  all_faithful1 cos_sound (hf x) h

theorem robust_tan (hf : FaithfulTan ty) {x : FScalar ty} {p : FScalar ty → Bool}
    (h : (faithful1 CR.tan x).all p = true) : p (tan x) = true :=
  all_faithful1 tan_sound (hf x) h

theorem robust_atan (hf : FaithfulAtan ty) {x : FScalar ty} {p : FScalar ty → Bool}
    (h : (faithful1 CR.atan x).all p = true) : p (atan x) = true :=
  all_faithful1 atan_sound (hf x) h

theorem robust_atan2 (hf : FaithfulAtan2 ty) {y x : FScalar ty} {p : FScalar ty → Bool}
    (h : (faithful2 CR.atan2 y x).all p = true) : p (atan2 y x) = true :=
  all_faithful2 atan2_sound (hf y x) h

theorem robust_hypot (hf : FaithfulHypot ty) {x y : FScalar ty} {p : FScalar ty → Bool}
    (h : (faithful2 CR.hypot x y).all p = true) : p (hypot x y) = true :=
  all_faithful2 hypot_sound (hf x y) h

end Aeneas.Std.Libm
