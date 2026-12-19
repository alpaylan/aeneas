module
public import Aeneas.Std.Float.IEEE
@[expose] public section

/-!
# Rust's float types and values (DESIGN.md §4.2)

A Rust float value is `FScalar ty`:
- `bits x`: a known bit pattern. Every value Rust can build exactly is one: literals that are not
  NaN, `from_bits`, every non-NaN arithmetic result, and the results of the bitwise operations.
  NaN patterns are included (`from_bits(0x7fc0_0001)` is `bits` of that pattern).
- `nan`: a NaN produced by an arithmetic operation. Rust leaves its sign, quiet bit and payload to
  a choice made per execution (`core::primitive_docs`, "NaN bit patterns"), so the model does not
  pick one. The few operations that would observe those bits return `Outcome.nondet` on it
  (`Nondet.lean`).

`FScalar` has a structural `DecidableEq`, which is *representation* equality (`-0 ≠ +0`, and
`nan = nan` as model values); it is never Rust's `==` (that is `FScalar.eq` in `Cmp.lean`).
There are deliberately no `BEq`, `LT`, `LE` or arithmetic notation instances (DESIGN.md §6).

This layer and everything it imports is kernel-computable and Mathlib-free.
-/

namespace Aeneas.Std

open IEEE

/-- Rust's floating-point types. -/
inductive FScalarTy where
  | F16
  | F32
  | F64
  | F128
deriving DecidableEq, Repr, Inhabited

namespace FScalarTy

/-- The exponent field width. -/
def e : FScalarTy → Nat
  | .F16 => 5 | .F32 => 8 | .F64 => 11 | .F128 => 15

/-- The trailing significand field width. -/
def m : FScalarTy → Nat
  | .F16 => 10 | .F32 => 23 | .F64 => 52 | .F128 => 112

/-- The bit width `1 + e + m` (16, 32, 64, 128). -/
def numBits (ty : FScalarTy) : Nat := 1 + ty.e + ty.m

/-- The byte width (2, 4, 8, 16). -/
def numBytes (ty : FScalarTy) : Nat := ty.numBits / 8

end FScalarTy

/-- A value of a Rust float type: a known bit pattern, or an arithmetic NaN whose bits Rust leaves
unspecified. -/
inductive FScalar (ty : FScalarTy) where
  | bits (x : IEEEFloat ty.e ty.m)
  | nan
deriving DecidableEq, Repr

abbrev F16 := FScalar .F16
abbrev F32 := FScalar .F32
abbrev F64 := FScalar .F64
abbrev F128 := FScalar .F128

namespace FScalar

variable {ty : FScalarTy}

/-- `+0.0`, which is also Rust's `Default::default()` for floats. -/
instance : Inhabited (FScalar ty) := ⟨.bits (IEEEFloat.zero false)⟩

/-- `from_bits`: the value with exactly the bit pattern `n` (taken modulo `2^numBits`). Exact on
every pattern, NaNs included (class B). -/
def ofBits (ty : FScalarTy) (n : Nat) : FScalar ty := .bits (.ofBits n)

/-- The result of an arithmetic operation of the IEEE core. The core returns a placeholder NaN
for every NaN result; in Rust that NaN is an arithmetic NaN, so it becomes `nan`. -/
def ofCore (x : IEEEFloat ty.e ty.m) : FScalar ty := if x.isNaN then .nan else .bits x

/-- A float literal, given by the bits Charon reports (DESIGN.md D11). A literal NaN comes from
const evaluation, which Rust lets choose NaN bits freely, so it is `nan`; any other literal is
exactly its bits. -/
def lit (ty : FScalarTy) (n : Nat) : FScalar ty := ofCore (.ofBits n)

/-- The value an operation that cannot observe NaN bits reads: the bits, or any NaN for `nan`
(the core's placeholder). Every IEEE arithmetic operation returns a NaN when an operand is a
NaN, and every comparison and classification only asks *whether* a value is a NaN, so these
operations give the same answer for every realisation of `nan`. -/
def toCore : FScalar ty → IEEEFloat ty.e ty.m
  | .bits x => x
  | .nan => .qnan

/-- Whether the value is a NaN (an arithmetic NaN or a NaN bit pattern). -/
def isNaN (x : FScalar ty) : Bool := x.toCore.isNaN

/-- The bits of a value that is known not to be the arithmetic NaN. -/
def bitsD : FScalar ty → Option (IEEEFloat ty.e ty.m)
  | .bits x => some x
  | .nan => none

/-! ## The NaN rule for arithmetic (class A of DESIGN.md §6)

An arithmetic operation runs the IEEE core on the values read by `toCore` and turns a NaN result
into `nan`. A NaN operand gives a NaN result in the core, so its bits never matter. -/

def arith1 (f : IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m) (x : FScalar ty) : FScalar ty :=
  ofCore (f x.toCore)

def arith2 (f : IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m)
    (x y : FScalar ty) : FScalar ty :=
  ofCore (f x.toCore y.toCore)

def arith3 (f : IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m)
    (x y z : FScalar ty) : FScalar ty :=
  ofCore (f x.toCore y.toCore z.toCore)

end FScalar
end Aeneas.Std
