module
public import Aeneas.Std.Float.IEEE.Pow2
@[expose] public section

/-!
# Exact and located values

Every operation in the core computes its result *before rounding* as an `Ext`. That result is
either a special value or a nonzero real number described by a `Located` value. Then one function,
`round` (in `Round.lean`), maps the `Ext` into the target format.

A `Located` value is a real number known exactly, or known up to its position inside one unit
interval:

  `(-1)^sign · (mant + δ) · 2^ex`, where `δ` is 0 if `loc = exact`, in (0, ½) if `below`, exactly ½
  if `half`, and in (½, 1) if `above`.

This is all correct rounding needs, in every mode, provided the mantissa carries a few guard bits
(`Located.Guarded`). Sums and products are exact dyadics. Quotients and square roots are located
with integer division and an integer square root. No rational or real arithmetic is needed. The
design follows Flocq's "inbetween" locations (Boldo and Melquiond).
-/

namespace Aeneas.Std.IEEE

/-- The rounding-direction attributes of IEEE 754-2019 §4.3. -/
inductive Mode where
  /-- roundTiesToEven: the default, and the mode of every Rust arithmetic operation. -/
  | rne
  /-- roundTiesToAway: Rust's `round`. -/
  | rna
  /-- roundTowardZero: Rust's `trunc` and float-to-integer `as` casts. -/
  | rtz
  /-- roundTowardPositive: Rust's `ceil`. -/
  | rup
  /-- roundTowardNegative: Rust's `floor`. -/
  | rdn
deriving DecidableEq, Repr, Inhabited

/-- Where the dropped part of a value lies within one unit of the kept part. It is the same
information as the (round bit, sticky bit) pair of a hardware rounder. -/
inductive Loc where
  | exact
  | below
  | half
  | above
deriving DecidableEq, Repr, Inhabited

/-- A nonzero real number, known exactly or up to its location (see the module doc).
Invariant: `mant > 0`. -/
structure Located where
  sign : Bool
  mant : Nat
  ex   : Int
  loc  : Loc
deriving DecidableEq, Repr

/-- Enough guard bits to round into precision `p`: either the value is exact, or its mantissa has
at least `p + 2` bits. `round` assumes this; the operations that produce inexact values (division
and square root) establish it. -/
def Located.Guarded (p : Nat) (x : Located) : Prop := x.loc = .exact ∨ 2 ^ (p + 1) ≤ x.mant

/-- An exact or located result, before rounding. -/
inductive Ext where
  | nan
  | inf  (sign : Bool)
  | zero (sign : Bool)
  | num  (x : Located)
deriving DecidableEq, Repr, Inhabited

namespace Ext

/-- The exact value of an integer. -/
def ofInt (z : Int) : Ext :=
  if z = 0 then .zero false else .num ⟨decide (z < 0), z.natAbs, 0, .exact⟩

/-- The exact value of a signed dyadic `t · 2^ex`. The sign of a zero result is passed in, because
it depends on the operation and the rounding mode. -/
def ofDyadic (zeroSign : Bool) (t : Int) (ex : Int) : Ext :=
  if t = 0 then .zero zeroSign else .num ⟨decide (t < 0), t.natAbs, ex, .exact⟩

end Ext
end Aeneas.Std.IEEE
