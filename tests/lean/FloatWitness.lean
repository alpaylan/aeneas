import Aeneas
import FloatLibrary
open Aeneas Aeneas.Std Result float_library

/-!
# Witnesses over extracted float code (DESIGN.md §9 M4)

The M3 golden test `FloatLibrary` (`tests/src/float-library.rs`), proved about with the M4 kit:
`step` for the monadic skeleton (every float function has a spec, `Float/Specs`), `float_eval`
for the closed float leaves and side conditions (compiled evaluation, checked by the kernel),
and `loop_of_fuel` for a loop. Not generated: this file is the end-to-end check of the kit.
-/

namespace float_library.witness

/-! ## Closed witnesses: the assertions of `test_library` -/

/-- `methods(4.0, 2.0) == 9.0`: `(|4|.sqrt().mul_add(2, 1)).floor() + 4.copysign(2)`. The
side condition of `copysign` (no sign copied from a NaN) is closed, and `float_eval` decides
it. -/
theorem methods_4_2 :
    methods (FScalar.lit .F64 0x4010000000000000) (FScalar.lit .F64 0x4000000000000000)
      ⦃ r => r = FScalar.lit .F64 0x4022000000000000 ⦄ := by
  unfold methods
  step*
  all_goals (subst_vars; float_eval)

/-- `min_max(1.0, 2.0) == (1.0, 2.0)`: no `+0.0`/`-0.0` tie, so both are determined. -/
theorem min_max_1_2 :
    min_max (FScalar.lit .F32 0x3f800000) (FScalar.lit .F32 0x40000000)
      ⦃ r => r = (FScalar.lit .F32 0x3f800000, FScalar.lit .F32 0x40000000) ⦄ := by
  unfold min_max
  step*
  all_goals (subst_vars; float_eval)

/-- `min(+0.0, -0.0)` is a nondeterministic choice in Rust: the model predicts nothing, and the
extracted function fails with `nondeterministic`. -/
theorem min_max_zeros :
    min_max (FScalar.lit .F32 0x0) (FScalar.lit .F32 0x80000000) = .fail .nondeterministic := by
  simp only [min_max, core.f32.F32.min, ↓float_eval, Outcome.toResult_nondet, bind_fail]

/-- … so it agrees with nothing: no claim can be built on it. -/
theorem min_max_zeros_not_det :
    ¬ (min_max (FScalar.lit .F32 0x0) (FScalar.lit .F32 0x80000000)).Det := by
  rw [min_max_zeros, Result.fail_det_iff]
  simp [Error.Determined]

/-- `unchecked(-2.5) == -2`: the truncation is in range, so `to_int_unchecked` is defined. -/
theorem unchecked_neg_2_5 :
    unchecked (FScalar.lit .F64 0xc004000000000000) ⦃ r => r.val = -2 ⦄ := by
  unfold unchecked
  step*
  all_goals (subst_vars; float_eval)

/-- `from_int(-3, 4) == 1.0`. -/
theorem from_int_neg3_4 :
    from_int (-3)#i32 4#u8 ⦃ r => r = FScalar.lit .F64 0x3ff0000000000000 ⦄ := by
  unfold from_int
  step*
  subst_vars
  float_eval

/-! ## Symbolic claims -/

/-- For every non-NaN `x`, the predicates are its NaN flag, its sign bit, its IEEE comparison
with `0.0` and its `total_cmp` key comparison. The escapes `is_sign_negative` and `total_cmp`
are determined exactly because `x` is not the arithmetic NaN. -/
theorem predicates_spec (x : Std.F64) (hx : x ≠ .nan) :
    predicates x ⦃ r => r.1 = x.isNan ∧ r.2.1 = x.signBit ∧
      r.2.2.1 = FScalar.partialCmp x (FScalar.lit .F64 0x0) ∧
      r.2.2.2 = compare (FScalar.totalKey x.toCore) (FScalar.totalKey (FScalar.lit .F64 0x0).toCore) ⦄ := by
  unfold predicates
  step*
  float_eval

/-- `libm x` for every libm (DESIGN.md §5.2): the claim quantifies over the `Libm` instance, and
holds for each. -/
theorem libm_spec [Libm] (x : Std.F64) :
    libm x ⦃ r => r = FScalar.add (FScalar.add (Libm.sin x) (Libm.log1p x)) (Libm.powi x 3) ⦄ := by
  unfold libm
  step*

/-! ## A loop: `loop_of_fuel` -/

/-- Halve `x` until it is below `1.0`, in the shape Aeneas extracts loops. -/
def halve_loop.body (x : Std.F64) : Result (ControlFlow Std.F64 Std.F64) :=
  if FScalar.lt x (FScalar.lit .F64 0x3ff0000000000000) then ok (ControlFlow.done x)
  else ok (ControlFlow.cont (FScalar.mul x (FScalar.lit .F64 0x3fe0000000000000)))

def halve_loop (x : Std.F64) : Result Std.F64 := loop halve_loop.body x

/-- `halve(8.0) == 0.5`: five iterations, run with fuel, each float test decided by
`float_eval`. -/
theorem halve_8 : halve_loop (FScalar.lit .F64 0x4020000000000000) = ok (FScalar.lit .F64 0x3fe0000000000000) := by
  apply loop_of_fuel (n := 5)
  simp only [loopFuel, halve_loop.body, ↓float_eval, ↓reduceIte, bind_ok]

/-! ## Negative control: a wrong witness does not go through -/

/-- `methods(4.0, 2.0)` is not `8.0`: the same proof script fails (the kernel-checked decision is
`False`). -/
example : True := by
  fail_if_success
    have : methods (FScalar.lit .F64 0x4010000000000000) (FScalar.lit .F64 0x4000000000000000)
        ⦃ r => r = FScalar.lit .F64 0x4020000000000000 ⦄ := by
      unfold methods
      step*
      all_goals (subst_vars; float_eval)
  trivial

end float_library.witness

#print axioms float_library.witness.methods_4_2
#print axioms float_library.witness.min_max_1_2
#print axioms float_library.witness.min_max_zeros
#print axioms float_library.witness.min_max_zeros_not_det
#print axioms float_library.witness.unchecked_neg_2_5
#print axioms float_library.witness.from_int_neg3_4
#print axioms float_library.witness.predicates_spec
#print axioms float_library.witness.libm_spec
#print axioms float_library.witness.halve_8
