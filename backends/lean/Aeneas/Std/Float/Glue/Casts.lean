module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Float.Rust.Casts
@[expose] public section

/-!
# `as` casts between floats and Aeneas's machine integers

Aeneas extracts `x as T` by direction (DESIGN.md §7.2): float → float is `FScalar.cast .F32 x`,
integer → float is `FScalar.ofUScalar .F64 x` / `FScalar.ofIScalar .F64 x`, and float → integer
is `FScalar.toUScalarSat .U8 x` / `FScalar.toIScalarSat .I32 x`. The last four are defined here,
over the Rust float layer's `ofInt` and `toIntSat` (`Float/Rust/Casts.lean`), with the bounds of
the integer type. All of them are pure: Rust's `as` never panics.
-/

namespace Aeneas.Std.FScalar

variable {fty : FScalarTy}

/-- `x as ty` for an unsigned integer `x`. -/
def ofUScalar {ity : UScalarTy} (ty : FScalarTy) (x : UScalar ity) : FScalar ty :=
  ofInt ty x.val

/-- `x as ty` for a signed integer `x`. -/
def ofIScalar {ity : IScalarTy} (ty : FScalarTy) (x : IScalar ity) : FScalar ty :=
  ofInt ty x.val

/-- `x as ity` for an unsigned integer type: truncating, saturating, NaN to `0`. The saturated
value is in `[0, 2^n - 1]`, so `BitVec.ofNat` keeps it exactly. -/
def toUScalarSat (ity : UScalarTy) (x : FScalar fty) : UScalar ity :=
  let (lo, hi) := intBounds false ity.numBits
  ⟨BitVec.ofNat ity.numBits (toIntSat lo hi x).toNat⟩

/-- `x as ity` for a signed integer type: truncating, saturating, NaN to `0`. The saturated
value is in `[-2^(n-1), 2^(n-1) - 1]`, so `BitVec.ofInt` keeps it exactly. -/
def toIScalarSat (ity : IScalarTy) (x : FScalar fty) : IScalar ity :=
  let (lo, hi) := intBounds true ity.numBits
  ⟨BitVec.ofInt ity.numBits (toIntSat lo hi x)⟩

end Aeneas.Std.FScalar
