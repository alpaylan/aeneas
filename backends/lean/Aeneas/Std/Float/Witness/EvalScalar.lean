module
public import Aeneas.Std.Float.Witness.Eval
public import Aeneas.Std.Scalar.Core
@[expose] public section

/-!
# `float_eval` on Aeneas's machine integers

`Lean.ToExpr` instances for `UScalar ty` and `IScalar ty`, so that `float_eval` evaluates leaves
of these types (`FScalar.toUScalarSat .U8 x`, `FpCategory.read_discriminant c`, …). A value is
printed as `UScalar.mk (BitVec.ofNat w n)` with the literal width `w` (`IScalar`: `BitVec.ofInt`).
`usize` and `isize` are not evaluated: their width is `System.Platform.numBits`, which the kernel
does not reduce (`FloatEval.platformDependent`).
-/

namespace Aeneas.Std

open Lean

instance : ToExpr UScalarTy where
  toExpr
    | .Usize => mkConst ``UScalarTy.Usize
    | .U8 => mkConst ``UScalarTy.U8
    | .U16 => mkConst ``UScalarTy.U16
    | .U32 => mkConst ``UScalarTy.U32
    | .U64 => mkConst ``UScalarTy.U64
    | .U128 => mkConst ``UScalarTy.U128
  toTypeExpr := mkConst ``UScalarTy

instance : ToExpr IScalarTy where
  toExpr
    | .Isize => mkConst ``IScalarTy.Isize
    | .I8 => mkConst ``IScalarTy.I8
    | .I16 => mkConst ``IScalarTy.I16
    | .I32 => mkConst ``IScalarTy.I32
    | .I64 => mkConst ``IScalarTy.I64
    | .I128 => mkConst ``IScalarTy.I128
  toTypeExpr := mkConst ``IScalarTy

instance {ty : UScalarTy} : ToExpr (UScalar ty) where
  toExpr x := mkApp2 (mkConst ``UScalar.mk) (toExpr ty)
    (mkApp2 (mkConst ``BitVec.ofNat) (toExpr ty.numBits) (toExpr x.bv.toNat))
  toTypeExpr := mkApp (mkConst ``UScalar) (toExpr ty)

instance {ty : IScalarTy} : ToExpr (IScalar ty) where
  toExpr x := mkApp2 (mkConst ``IScalar.mk) (toExpr ty)
    (mkApp2 (mkConst ``BitVec.ofInt) (toExpr ty.numBits) (toExpr x.bv.toInt))
  toTypeExpr := mkApp (mkConst ``IScalar) (toExpr ty)

end Aeneas.Std
