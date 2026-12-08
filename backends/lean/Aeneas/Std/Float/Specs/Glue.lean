module
public import Aeneas.Std.Float.Glue
public import Aeneas.Std.Float.Specs.Derive
public import Aeneas.Std.Float.Specs.Outcome
public import Aeneas.Std.Float.Specs.Rust
public meta import Aeneas.Tactic.Step.Init
@[expose] public section

/-!
# The `step` specs of the extraction glue (`Float/Glue/*`)

Every glue function the extraction maps (M3) gets its spec here, by the rules of
`Specs/Derive.lean` in `unfolding` mode: a pure method steps to its Rust-layer body
(`lift (core.f64.F64.abs x) ⦃ y => y = FScalar.abs x ⦄`), a trait method returning `ok e` steps
to `e`, and a method defined by an `Outcome` (`min`, `copysign`, `to_int_unchecked`, …) inherits
the honest spec of `Specs/Outcome.lean`, hypotheses included.

Written by hand: `to_bits`, `to_le_bytes` and `to_be_bytes` of `f32` and `f64`, whose bodies
are `do` blocks (Rust's own definitions). The generic `to_int_unchecked` gets one spec per
`FloatToInt` implementation (`derive_float_specs_at`), as the extracted call names the
implementation: `core.f64.F64.to_int_unchecked F64.Insts.CoreConvertNumFloatToIntI32 x`.

The constants (`core.f64.consts.PI`, …) are values, not calls: they appear as terms in
extracted code, and `float_eval` evaluates them.
-/

namespace Aeneas.Std

open Result WP

/-! ## `to_bits` and the byte conversions -/

private theorem toNat_lt_32 (x : F32) : x.toCore.toNat < 2 ^ 32 := IEEE.IEEEFloat.toNat_lt _

private theorem toNat_lt_64 (x : F64) : x.toCore.toNat < 2 ^ 64 := IEEE.IEEEFloat.toNat_lt _

@[step]
theorem core.f32.F32.to_bits.spec (x : F32) (h : x ≠ .nan) :
    core.f32.F32.to_bits x ⦃ u => u.val = x.toCore.toNat ⦄ := by
  simp only [core.f32.F32.to_bits, FScalar.toBits_eq_ok h, Outcome.toResult_ok, bind_tc_ok,
    WP.spec_ok, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (toNat_lt_32 x)

@[step]
theorem core.f64.F64.to_bits.spec (x : F64) (h : x ≠ .nan) :
    core.f64.F64.to_bits x ⦃ u => u.val = x.toCore.toNat ⦄ := by
  simp only [core.f64.F64.to_bits, FScalar.toBits_eq_ok h, Outcome.toResult_ok, bind_tc_ok,
    WP.spec_ok, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (toNat_lt_64 x)

@[step]
theorem core.f32.F32.to_le_bytes.spec (x : F32) (h : x ≠ .nan) :
    core.f32.F32.to_le_bytes x ⦃ bs => bs = core.num.U32.to_le_bytes ⟨BitVec.ofNat 32 x.toCore.toNat⟩ ⦄ := by
  simp only [core.f32.F32.to_le_bytes, core.f32.F32.to_bits, FScalar.toBits_eq_ok h,
    Outcome.toResult_ok, bind_tc_ok, WP.spec_ok]

@[step]
theorem core.f32.F32.to_be_bytes.spec (x : F32) (h : x ≠ .nan) :
    core.f32.F32.to_be_bytes x ⦃ bs => bs = core.num.U32.to_be_bytes ⟨BitVec.ofNat 32 x.toCore.toNat⟩ ⦄ := by
  simp only [core.f32.F32.to_be_bytes, core.f32.F32.to_bits, FScalar.toBits_eq_ok h,
    Outcome.toResult_ok, bind_tc_ok, WP.spec_ok]

@[step]
theorem core.f64.F64.to_le_bytes.spec (x : F64) (h : x ≠ .nan) :
    core.f64.F64.to_le_bytes x ⦃ bs => bs = core.num.U64.to_le_bytes ⟨BitVec.ofNat 64 x.toCore.toNat⟩ ⦄ := by
  simp only [core.f64.F64.to_le_bytes, core.f64.F64.to_bits, FScalar.toBits_eq_ok h,
    Outcome.toResult_ok, bind_tc_ok, WP.spec_ok]

@[step]
theorem core.f64.F64.to_be_bytes.spec (x : F64) (h : x ≠ .nan) :
    core.f64.F64.to_be_bytes x ⦃ bs => bs = core.num.U64.to_be_bytes ⟨BitVec.ofNat 64 x.toCore.toNat⟩ ⦄ := by
  simp only [core.f64.F64.to_be_bytes, core.f64.F64.to_bits, FScalar.toBits_eq_ok h,
    Outcome.toResult_ok, bind_tc_ok, WP.spec_ok]

theorem core.f32.F32.to_bits_nan : core.f32.F32.to_bits .nan = .fail .nondeterministic := by
  simp only [core.f32.F32.to_bits, FScalar.toBits, Outcome.toResult_nondet, bind_tc_fail]
theorem core.f64.F64.to_bits_nan : core.f64.F64.to_bits .nan = .fail .nondeterministic := by
  simp only [core.f64.F64.to_bits, FScalar.toBits, Outcome.toResult_nondet, bind_tc_fail]

/-! ## Everything else, derived -/

derive_float_specs unfolding Aeneas.Std.Float.Glue.Casts Aeneas.Std.Float.Glue.Consts
  Aeneas.Std.Float.Glue.Libm Aeneas.Std.Float.Glue.Methods Aeneas.Std.Float.Glue.Traits

derive_float_specs_at core.f32.F32.to_int_unchecked core.f64.F64.to_int_unchecked
  in Aeneas.Std.Float.Glue.Traits

end Aeneas.Std
