module
public import Aeneas.Std.Float.Step.Derive
public import Aeneas.Std.Float.Glue
@[expose] public section

/-!
# The `step` specs of the Rust float layer and of the glue

Hand-written first: the bit reads `to_bits` and `to_*_bytes`, whose definitions bind a class E
outcome and then compute (no single shape of `Step/Derive.lean` fits). Their precondition is
the same as for every class E operation: the model predicts a value (`(FScalar.toBits x).isOk`,
i.e. `x` is not the arithmetic NaN, `FScalar.toBits_isOk_iff`).

Then every other function of every module of the float layer, derived from its definition.
-/

namespace Aeneas.Std

open Result WP FloatStep

/-! ## Generic lemmas for the bit reads -/

theorem FScalar.toBits_lt {ty : FScalarTy} {x : FScalar ty} {n : Nat} (h : FScalar.toBits x = .ok n) :
    n < 2 ^ ty.numBits := by
  cases x with
  | bits b => simp only [FScalar.toBits_bits, Outcome.ok.injEq] at h; subst h; exact b.toNat_lt
  | nan => cases h

/-- The bits of a value as an unsigned integer of the same width. -/
theorem FScalar.toBits_spec {ty : FScalarTy} {ity : UScalarTy} (hw : ity.numBits = ty.numBits)
    (x : FScalar ty) (h : (FScalar.toBits x).isOk = true) :
    (do let n ← (FScalar.toBits x).toResult; ok (⟨BitVec.ofNat ity.numBits n⟩ : UScalar ity))
      ⦃ z => FScalar.toBits x = .ok z.val ⦄ := by
  obtain ⟨n, hn⟩ := Outcome.isOk_iff.1 h
  have hlt := FScalar.toBits_lt hn
  have hlt' : n < 2 ^ ity.numBits := hw ▸ hlt
  rw [hn]
  simp only [Outcome.toResult_ok, bind_tc_ok, spec_ok, Outcome.ok.injEq]
  show n = (BitVec.ofNat ity.numBits n).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']

/-- A computation on the bits, after the bits. -/
theorem spec_bits_then {α β : Type} {m : Result α} {P : α → Prop} {f : α → β} (h : m ⦃ P ⦄) :
    (do let a ← m; ok (f a)) ⦃ z => ∃ a, P a ∧ z = f a ⦄ :=
  spec_bind h (fun a ha => by simp only [spec_ok]; exact ⟨a, ha, rfl⟩)

/-! ## `to_bits` and the byte reads (class E) -/

@[step] theorem core.f32.F32.to_bits.spec (x : F32) (h : (FScalar.toBits x).isOk = true) :
    core.f32.F32.to_bits x ⦃ z => FScalar.toBits x = .ok z.val ⦄ :=
  FScalar.toBits_spec (ity := .U32) rfl x h

@[step] theorem core.f64.F64.to_bits.spec (x : F64) (h : (FScalar.toBits x).isOk = true) :
    core.f64.F64.to_bits x ⦃ z => FScalar.toBits x = .ok z.val ⦄ :=
  FScalar.toBits_spec (ity := .U64) rfl x h

@[step] theorem core.f32.F32.to_le_bytes.spec (x : F32) (h : (FScalar.toBits x).isOk = true) :
    core.f32.F32.to_le_bytes x ⦃ z => ∃ b : U32, FScalar.toBits x = .ok b.val ∧ z = core.num.U32.to_le_bytes b ⦄ :=
  spec_bits_then (core.f32.F32.to_bits.spec x h)

@[step] theorem core.f32.F32.to_be_bytes.spec (x : F32) (h : (FScalar.toBits x).isOk = true) :
    core.f32.F32.to_be_bytes x ⦃ z => ∃ b : U32, FScalar.toBits x = .ok b.val ∧ z = core.num.U32.to_be_bytes b ⦄ :=
  spec_bits_then (core.f32.F32.to_bits.spec x h)

@[step] theorem core.f32.F32.to_ne_bytes.spec (x : F32) (h : (FScalar.toBits x).isOk = true) :
    core.f32.F32.to_ne_bytes x ⦃ z => ∃ b : U32, FScalar.toBits x = .ok b.val ∧ z = core.num.U32.to_le_bytes b ⦄ :=
  core.f32.F32.to_le_bytes.spec x h

@[step] theorem core.f64.F64.to_le_bytes.spec (x : F64) (h : (FScalar.toBits x).isOk = true) :
    core.f64.F64.to_le_bytes x ⦃ z => ∃ b : U64, FScalar.toBits x = .ok b.val ∧ z = core.num.U64.to_le_bytes b ⦄ :=
  spec_bits_then (core.f64.F64.to_bits.spec x h)

@[step] theorem core.f64.F64.to_be_bytes.spec (x : F64) (h : (FScalar.toBits x).isOk = true) :
    core.f64.F64.to_be_bytes x ⦃ z => ∃ b : U64, FScalar.toBits x = .ok b.val ∧ z = core.num.U64.to_be_bytes b ⦄ :=
  spec_bits_then (core.f64.F64.to_bits.spec x h)

@[step] theorem core.f64.F64.to_ne_bytes.spec (x : F64) (h : (FScalar.toBits x).isOk = true) :
    core.f64.F64.to_ne_bytes x ⦃ z => ∃ b : U64, FScalar.toBits x = .ok b.val ∧ z = core.num.U64.to_le_bytes b ⦄ :=
  core.f64.F64.to_le_bytes.spec x h

/-! ## `to_int_unchecked`, one spec per integer type (the method takes the `FloatToInt` instance) -/

derive_float_step_spec core.f32.F32.to_int_unchecked F32.Insts.CoreConvertNumFloatToIntU8 as core.f32.F32.to_int_unchecked.spec_U8
derive_float_step_spec core.f32.F32.to_int_unchecked F32.Insts.CoreConvertNumFloatToIntU16 as core.f32.F32.to_int_unchecked.spec_U16
derive_float_step_spec core.f32.F32.to_int_unchecked F32.Insts.CoreConvertNumFloatToIntU32 as core.f32.F32.to_int_unchecked.spec_U32
derive_float_step_spec core.f32.F32.to_int_unchecked F32.Insts.CoreConvertNumFloatToIntU64 as core.f32.F32.to_int_unchecked.spec_U64
derive_float_step_spec core.f32.F32.to_int_unchecked F32.Insts.CoreConvertNumFloatToIntU128 as core.f32.F32.to_int_unchecked.spec_U128
derive_float_step_spec core.f32.F32.to_int_unchecked F32.Insts.CoreConvertNumFloatToIntUsize as core.f32.F32.to_int_unchecked.spec_Usize
derive_float_step_spec core.f32.F32.to_int_unchecked F32.Insts.CoreConvertNumFloatToIntI8 as core.f32.F32.to_int_unchecked.spec_I8
derive_float_step_spec core.f32.F32.to_int_unchecked F32.Insts.CoreConvertNumFloatToIntI16 as core.f32.F32.to_int_unchecked.spec_I16
derive_float_step_spec core.f32.F32.to_int_unchecked F32.Insts.CoreConvertNumFloatToIntI32 as core.f32.F32.to_int_unchecked.spec_I32
derive_float_step_spec core.f32.F32.to_int_unchecked F32.Insts.CoreConvertNumFloatToIntI64 as core.f32.F32.to_int_unchecked.spec_I64
derive_float_step_spec core.f32.F32.to_int_unchecked F32.Insts.CoreConvertNumFloatToIntI128 as core.f32.F32.to_int_unchecked.spec_I128
derive_float_step_spec core.f32.F32.to_int_unchecked F32.Insts.CoreConvertNumFloatToIntIsize as core.f32.F32.to_int_unchecked.spec_Isize
derive_float_step_spec core.f64.F64.to_int_unchecked F64.Insts.CoreConvertNumFloatToIntU8 as core.f64.F64.to_int_unchecked.spec_U8
derive_float_step_spec core.f64.F64.to_int_unchecked F64.Insts.CoreConvertNumFloatToIntU16 as core.f64.F64.to_int_unchecked.spec_U16
derive_float_step_spec core.f64.F64.to_int_unchecked F64.Insts.CoreConvertNumFloatToIntU32 as core.f64.F64.to_int_unchecked.spec_U32
derive_float_step_spec core.f64.F64.to_int_unchecked F64.Insts.CoreConvertNumFloatToIntU64 as core.f64.F64.to_int_unchecked.spec_U64
derive_float_step_spec core.f64.F64.to_int_unchecked F64.Insts.CoreConvertNumFloatToIntU128 as core.f64.F64.to_int_unchecked.spec_U128
derive_float_step_spec core.f64.F64.to_int_unchecked F64.Insts.CoreConvertNumFloatToIntUsize as core.f64.F64.to_int_unchecked.spec_Usize
derive_float_step_spec core.f64.F64.to_int_unchecked F64.Insts.CoreConvertNumFloatToIntI8 as core.f64.F64.to_int_unchecked.spec_I8
derive_float_step_spec core.f64.F64.to_int_unchecked F64.Insts.CoreConvertNumFloatToIntI16 as core.f64.F64.to_int_unchecked.spec_I16
derive_float_step_spec core.f64.F64.to_int_unchecked F64.Insts.CoreConvertNumFloatToIntI32 as core.f64.F64.to_int_unchecked.spec_I32
derive_float_step_spec core.f64.F64.to_int_unchecked F64.Insts.CoreConvertNumFloatToIntI64 as core.f64.F64.to_int_unchecked.spec_I64
derive_float_step_spec core.f64.F64.to_int_unchecked F64.Insts.CoreConvertNumFloatToIntI128 as core.f64.F64.to_int_unchecked.spec_I128
derive_float_step_spec core.f64.F64.to_int_unchecked F64.Insts.CoreConvertNumFloatToIntIsize as core.f64.F64.to_int_unchecked.spec_Isize

/-! ## Everything else, derived -/

derive_float_step_specs in Aeneas.Std.Float.Rust.Ty
derive_float_step_specs in Aeneas.Std.Float.Rust.Nondet
derive_float_step_specs in Aeneas.Std.Float.Rust.Arith
derive_float_step_specs in Aeneas.Std.Float.Rust.Cmp
derive_float_step_specs in Aeneas.Std.Float.Rust.Casts
derive_float_step_specs in Aeneas.Std.Float.Rust.Intrinsics
derive_float_step_specs in Aeneas.Std.Float.Rust.Bits
derive_float_step_specs in Aeneas.Std.Float.Rust.Consts
derive_float_step_specs in Aeneas.Std.Float.Rust.Methods
derive_float_step_specs in Aeneas.Std.Float.Rust.Libm
derive_float_step_specs in Aeneas.Std.Float.Rust.Result
derive_float_step_specs in Aeneas.Std.Float.Glue.Casts
derive_float_step_specs in Aeneas.Std.Float.Glue.Consts
derive_float_step_specs in Aeneas.Std.Float.Glue.Libm
derive_float_step_specs in Aeneas.Std.Float.Glue.Methods
derive_float_step_specs in Aeneas.Std.Float.Glue.Traits

end Aeneas.Std
