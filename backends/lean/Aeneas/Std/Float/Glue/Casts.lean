module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Float.Rust.Casts
public import Aeneas.Std.Float.Rust.Result
@[expose] public section

/-!
# `as` casts between floats and Aeneas's machine integers

Aeneas extracts `x as T` by direction (DESIGN.md §7.2): float → float is `FScalar.cast .F32 x`,
integer → float is `FScalar.ofUScalar .F64 x` / `FScalar.ofIScalar .F64 x`, and float → integer
is `FScalar.toUScalarSat .U8 x` / `FScalar.toIScalarSat .I32 x`. The last four are defined here,
over the Rust float layer's `ofInt` and `toIntSat` (`Float/Rust/Casts.lean`), with the bounds of
the integer type. All of them are pure: Rust's `as` never panics.

The methods of the sealed trait `FloatToInt` (`Glue/Traits.lean`) are defined here too:
`to_int_unchecked`, over the Rust float layer's `toIntUnchecked` (undefined behaviour outside the
range of the integer type), and `to_int_checked`, which is `some` exactly where
`to_int_unchecked` is defined. Rust's body checks `LOW_THRESHOLD < x < HIGH_THRESHOLD`, with the
thresholds the first floats outside the range (core/src/convert/num.rs): these are the finite
floats whose truncation lies in the range.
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

/-- `x.to_int_unchecked::<ity>()` for an unsigned integer type, in the Rust float layer's
`Outcome`: undefined behaviour unless the truncation of `x` is in the range of `ity`. -/
def toUScalarOutcome (ity : UScalarTy) (x : FScalar fty) : Outcome (UScalar ity) :=
  let (lo, hi) := intBounds false ity.numBits
  (fun z => ⟨BitVec.ofNat ity.numBits z.toNat⟩) <$> toIntUnchecked lo hi x

/-- `x.to_int_unchecked::<ity>()` for a signed integer type, in `Outcome`. -/
def toIScalarOutcome (ity : IScalarTy) (x : FScalar fty) : Outcome (IScalar ity) :=
  let (lo, hi) := intBounds true ity.numBits
  (fun z => ⟨BitVec.ofInt ity.numBits z⟩) <$> toIntUnchecked lo hi x

/-- `x.to_int_unchecked::<ity>()` for an unsigned integer type. -/
def toUScalarUnchecked (ity : UScalarTy) (x : FScalar fty) : Result (UScalar ity) :=
  (toUScalarOutcome ity x).toResult

/-- `x.to_int_unchecked::<ity>()` for a signed integer type. -/
def toIScalarUnchecked (ity : IScalarTy) (x : FScalar fty) : Result (IScalar ity) :=
  (toIScalarOutcome ity x).toResult

/-- `FloatToInt::<ity>::to_int_checked(x)` for an unsigned integer type. -/
def toUScalarChecked (ity : UScalarTy) (x : FScalar fty) : Option (UScalar ity) :=
  match toUScalarOutcome ity x with
  | .ok v => some v
  | _ => none

/-- `FloatToInt::<ity>::to_int_checked(x)` for a signed integer type. -/
def toIScalarChecked (ity : IScalarTy) (x : FScalar fty) : Option (IScalar ity) :=
  match toIScalarOutcome ity x with
  | .ok v => some v
  | _ => none

end Aeneas.Std.FScalar
