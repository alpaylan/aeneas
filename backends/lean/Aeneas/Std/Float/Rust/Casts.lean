module
public import Aeneas.Std.Float.Rust.Nondet
public import Aeneas.Std.Float.Rust.Ty
@[expose] public section

/-!
# `as` casts involving floats (the Rust Reference, "Numeric cast")

- float → float: rounds to nearest, ties to even; a NaN becomes an arithmetic NaN (class A).
  Widening is exact.
- integer → float: rounds to nearest, ties to even; never a NaN. A value too large for the
  format (only `u128` → `f32` and the 32-bit-and-wider types → `f16`) rounds to infinity.
- float → integer: rounds towards zero, saturates at the integer type's bounds, and a NaN gives
  `0` (class C: only NaN-ness is read).
- `to_int_unchecked` (class G): undefined behaviour unless the value is not a NaN, not infinite,
  and its truncation is representable.

Integer types are given by their bounds `lo ≤ hi`, so one definition serves the twelve types;
the Aeneas glue supplies the bounds of `IScalarTy`/`UScalarTy`.
-/

namespace Aeneas.Std.FScalar

open IEEE

variable {ty : FScalarTy}

/-- `x as ty'` between float types. -/
def cast (ty' : FScalarTy) (x : FScalar ty) : FScalar ty' := ofCore (IEEEFloat.convert .rne x.toCore)

/-- `z as ty` for an integer `z` of any integer type. -/
def ofInt (ty : FScalarTy) (z : Int) : FScalar ty := .bits (IEEEFloat.ofInt .rne z)

/-- `x as I` for an integer type with bounds `lo ≤ hi`: truncating, saturating, NaN to `0`. -/
def toIntSat (lo hi : Int) (x : FScalar ty) : Int :=
  match IEEEFloat.toInt .rtz x.toCore with
  | .nan => 0
  | .inf s => if s then lo else hi
  | .int z => max lo (min hi z)

/-- `x.to_int_unchecked::<I>()` for an integer type with bounds `lo ≤ hi`. -/
def toIntUnchecked (lo hi : Int) (x : FScalar ty) : Outcome Int :=
  match IEEEFloat.toInt .rtz x.toCore with
  | .int z => if lo ≤ z ∧ z ≤ hi then .ok z else .undef
  | _ => .undef

/-- The bounds of the integer type with `w` bits, signed or not (`i8` … `u128`). -/
def intBounds (signed : Bool) (w : Nat) : Int × Int :=
  if signed then (-(2 ^ (w - 1) : Nat), (2 ^ (w - 1) : Nat) - 1) else (0, (2 ^ w : Nat) - 1)

end Aeneas.Std.FScalar
