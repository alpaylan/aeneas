import Aeneas
open Aeneas Aeneas.Std Aeneas.Std.IEEE Aeneas.Std.LibmCR

/-!
# Robust witnesses (DESIGN.md §5.2, milestone M5)

Refutations that hold for *every* `Libm` whose functions are faithful (each call returns the
rounding of the exact value down or up), not just for one implementation. Each proof is the
finite case split of `CRSpec/Faithful.lean`: the kernel computes the faithful set with the
reference functions in the directed modes and checks the property on every member.
-/

namespace float_robust

-- The claims hold for every `Libm`: the instance argument is the point, not a missing instance.
set_option linter.concreteInstances false

/-- `std::f32::consts::PI`. -/
def pi32 : F32 := FScalar.lit .F32 0x40490fdb
def zero32 : F32 := FScalar.lit .F32 0x0
def one32 : F32 := FScalar.lit .F32 0x3f800000

/-- One call: `sin(PI) == 0.0` is false on every platform with a faithful `sinf`. (The exact
value is `sin(π - 8.74e-8…) ≈ -8.74e-8`; its two faithful roundings are `0xb3bbbd2f` and
`0xb3bbbd2e`.) -/
theorem sin_pi_ne_zero [Libm] (hs : Libm.FaithfulSin .F32) :
    FScalar.eq (Libm.sin pi32) zero32 = false := by
  have := Libm.robust_sin hs (x := pi32) (p := fun s => !FScalar.eq s zero32) (by decide +kernel)
  simpa using this

/-- `s * s + c * c == 1.0` in `f32` arithmetic. -/
def pythagoras (s c : F32) : Bool :=
  FScalar.eq (FScalar.add (FScalar.mul s s) (FScalar.mul c c)) one32

/-- The input: `1.2473…` (`0x3f9fa89a`), found by a search over the faithful sets. -/
def x0 : F32 := FScalar.lit .F32 0x3f9fa89a

/-- Two calls: `sin(x0)² + cos(x0)² == 1.0` is false for every faithful `sinf` and `cosf`, in
all four combinations of their roundings, nested as two case splits of two leaves each. -/
theorem pythagoras_fails [Libm] (hs : Libm.FaithfulSin .F32) (hc : Libm.FaithfulCos .F32) :
    pythagoras (Libm.sin x0) (Libm.cos x0) = false := by
  have hsplit := Libm.robust_sin hs (x := x0)
    (p := fun s => (faithful1 CR.cos x0).all fun c => !pythagoras s c) (by decide +kernel)
  have := Libm.robust_cos hc hsplit
  simpa using this

/-- The hypothesis is not vacuous: the reference's own results are among the faithful values
(here, its `sin(PI)` is the rounding up). -/
theorem reference_sin_pi :
    Libm.sin (self := Libm.correctlyRounded) pi32 = FScalar.lit .F32 0xb3bbbd2e := by
  decide +kernel

end float_robust
