module
public import Aeneas.Std.Float.Rust.Ty
@[expose] public section

/-!
# Arithmetic operators (`+ - * / %` and unary `-`)

Rust's binary float operators round to nearest, ties to even (the only mode Rust exposes), and
follow the NaN rule of `FScalar.arith2` (class A of DESIGN.md §6). `%` is the C `fmod`
remainder (`core::ops::Rem` for floats: "the remainder has the same sign as the dividend and is
computed as `x - (x / y).trunc() * y`", computed exactly).

Unary `-` is *bitwise* (class B): it flips the sign bit of any value, NaNs included
(`core::primitive_docs`, "NaN bit patterns": negation, `abs`, `copysign` and `signum` "are
bitwise operations"). The sign of an arithmetic NaN is unknown before and after, so `-nan = nan`.
-/

namespace Aeneas.Std.FScalar

open IEEE

variable {ty : FScalarTy}

/-- `x + y`. -/
def add (x y : FScalar ty) : FScalar ty := arith2 (IEEEFloat.add .rne) x y

/-- `x - y`. -/
def sub (x y : FScalar ty) : FScalar ty := arith2 (IEEEFloat.sub .rne) x y

/-- `x * y`. -/
def mul (x y : FScalar ty) : FScalar ty := arith2 (IEEEFloat.mul .rne) x y

/-- `x / y`. -/
def div (x y : FScalar ty) : FScalar ty := arith2 (IEEEFloat.div .rne) x y

/-- `x % y`, the exact `fmod` remainder. -/
def rem (x y : FScalar ty) : FScalar ty := arith2 IEEEFloat.fmod x y

/-- `-x`: flips the sign bit (bitwise). -/
def neg : FScalar ty → FScalar ty
  | .bits x => .bits x.neg
  | .nan => .nan

end Aeneas.Std.FScalar
