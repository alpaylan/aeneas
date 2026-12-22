module
public import Aeneas.Std.Float.Rust.Intrinsics
public import Aeneas.Std.Float.Rust.Nondet
@[expose] public section

/-!
# Bits, bytes, signs, classification and the total order

- Exact on `bits`, and pure: `from_bits`, `from_*_bytes`, `next_up`, `next_down` (class B).
- Pure observations that do not depend on NaN bits: `is_nan`, `is_infinite`, `is_finite`,
  `is_normal`, `is_subnormal`, `classify` (class C). `classify` reads `to_bits` in its source,
  but every NaN pattern has the category `Nan`, so its answer is determined.
- Escapes (class E): `to_bits`, `to_*_bytes`, `is_sign_positive`, `is_sign_negative`,
  `total_cmp`. On `bits` they are exact; on an arithmetic NaN they return `nondet`, because their
  answer depends on the NaN's sign or payload.

Source: `library/core/src/num/f32.rs` (and `f16.rs`, `f64.rs`, `f128.rs`, identical up to the
width) of nightly-2026-11-25. `to_ne_bytes`/`from_ne_bytes` are the little-endian versions: the
model's targets (aarch64, x86_64) are little-endian.
-/

namespace Aeneas.Std

open IEEE

/-- `core::num::FpCategory`, in declaration order. -/
inductive FpCategory where
  | Nan
  | Infinite
  | Zero
  | Subnormal
  | Normal
deriving DecidableEq, Repr, Inhabited

namespace FScalar

variable {ty : FScalarTy}

/-! ## Escapes -/

/-- `to_bits` (class E). -/
def toBits : FScalar ty → Outcome Nat
  | .bits x => .ok x.toNat
  | .nan => .nondet

/-- The bytes of `n`, least significant first. -/
def leBytes (k n : Nat) : List Nat := (List.range k).map fun i => (n >>> (8 * i)) % 256

/-- `to_le_bytes`: "`self.to_bits().to_le_bytes()`". -/
def toLeBytes (x : FScalar ty) : Outcome (List Nat) := (leBytes ty.numBytes ·) <$> x.toBits

/-- `to_be_bytes`: "`self.to_bits().to_be_bytes()`". -/
def toBeBytes (x : FScalar ty) : Outcome (List Nat) := (fun n => (leBytes ty.numBytes n).reverse) <$> x.toBits

/-- `to_ne_bytes` (little-endian targets). -/
def toNeBytes (x : FScalar ty) : Outcome (List Nat) := x.toLeBytes

/-- `is_sign_negative`: "`self.to_bits() & 0x8000_0000 != 0`" (class E). -/
def isSignNegative : FScalar ty → Outcome Bool
  | .bits x => .ok x.sign
  | .nan => .nondet

/-- `is_sign_positive`: "`!self.is_sign_negative()`" (class E). -/
def isSignPositive (x : FScalar ty) : Outcome Bool := (! ·) <$> x.isSignNegative

/-- The integer `total_cmp` compares: the bits read as a two's complement integer, with all bits
but the sign flipped when the sign is set ("`left ^= (((left >> 31) as u32) >> 1) as i32`").
For a negative pattern with magnitude field `mag` that is `-1 - mag`. -/
def totalKey (x : IEEEFloat ty.e ty.m) : Int :=
  let mag := x.toNat % 2 ^ (ty.e + ty.m)
  if x.sign then -1 - (mag : Int) else mag

/-- `total_cmp` (class E): IEEE totalOrder on bit patterns. -/
def totalCmp : FScalar ty → FScalar ty → Outcome Ordering
  | .bits x, .bits y => .ok (compare (totalKey x) (totalKey y))
  | _, _ => .nondet

/-! ## Exact constructions -/

/-- `from_bits`. -/
def fromBits (ty : FScalarTy) (n : Nat) : FScalar ty := ofBits ty n

/-- The number with the given bytes, least significant first. -/
def ofLeBytes (bs : List Nat) : Nat := bs.foldr (fun b acc => b % 256 + 256 * acc) 0

/-- `from_le_bytes`: "`Self::from_bits(u32::from_le_bytes(bytes))`". -/
def fromLeBytes (ty : FScalarTy) (bs : List Nat) : FScalar ty := ofBits ty (ofLeBytes bs)

/-- `from_be_bytes`. -/
def fromBeBytes (ty : FScalarTy) (bs : List Nat) : FScalar ty := ofBits ty (ofLeBytes bs.reverse)

/-- `from_ne_bytes` (little-endian targets). -/
def fromNeBytes (ty : FScalarTy) (bs : List Nat) : FScalar ty := fromLeBytes ty bs

/-- `next_up`: "`if self.is_nan() || bits == Self::INFINITY.to_bits() { return self; }`, then
`TINY_BITS` from a zero, `bits + 1` for a positive value, `bits - 1` for a negative one". -/
def nextUp : FScalar ty → FScalar ty
  | .nan => .nan
  | .bits x =>
    if x.isNaN || x == IEEEFloat.inf false then .bits x else
    let b := x.toNat
    let abs := b % 2 ^ (ty.e + ty.m)
    .bits (.ofBits (if abs = 0 then 1 else if b = abs then b + 1 else b - 1))

/-- `next_down`, symmetric to `next_up` (`NEG_TINY_BITS` from a zero). -/
def nextDown : FScalar ty → FScalar ty
  | .nan => .nan
  | .bits x =>
    if x.isNaN || x == IEEEFloat.inf true then .bits x else
    let b := x.toNat
    let abs := b % 2 ^ (ty.e + ty.m)
    .bits (.ofBits (if abs = 0 then 2 ^ (ty.e + ty.m) + 1 else if b = abs then b - 1 else b + 1))

/-! ## Classification (class C) -/

/-- `classify`. -/
def classify (x : FScalar ty) : FpCategory :=
  let c := x.toCore
  if c.isNaN then .Nan else if c.isInf then .Infinite else if c.isZero then .Zero
  else if c.isSubnormal then .Subnormal else .Normal

/-- `is_nan`: "`self != self`". -/
def isNan (x : FScalar ty) : Bool := ne x x

/-- `is_infinite`: "`(self == f32::INFINITY) | (self == f32::NEG_INFINITY)`". -/
def isInfinite (x : FScalar ty) : Bool :=
  eq x (.bits (IEEEFloat.inf false)) || eq x (.bits (IEEEFloat.inf true))

/-- `is_finite`: "`self.abs() < Self::INFINITY`". -/
def isFinite (x : FScalar ty) : Bool := lt (fabs x) (.bits (IEEEFloat.inf false))

/-- `is_subnormal`: "`matches!(self.classify(), FpCategory::Subnormal)`". -/
def isSubnormal (x : FScalar ty) : Bool := x.classify == .Subnormal

/-- `is_normal`: "`matches!(self.classify(), FpCategory::Normal)`". -/
def isNormal (x : FScalar ty) : Bool := x.classify == .Normal

end FScalar
end Aeneas.Std
