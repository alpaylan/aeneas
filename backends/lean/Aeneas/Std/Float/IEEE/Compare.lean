module
public import Aeneas.Std.Float.IEEE.Bits
@[expose] public section

/-!
# IEEE comparison

The four-way comparison of IEEE 754-2019 §5.11: less, equal, greater, or unordered (`none`) when
either operand is a NaN. `-0` and `+0` compare equal.
-/

namespace Aeneas.Std.IEEE.IEEEFloat

variable {e m : Nat}

/-- An integer whose order is the order of the real values, for non-NaN `x`. The magnitude bits
(exponent field, then significand field) are monotone in the magnitude, so the key is the signed
magnitude field, and both zeros map to `0`. -/
def orderKey (x : IEEEFloat e m) : Int :=
  let mag := x.toNat % 2 ^ (e + m)
  if x.sign then -(mag : Int) else mag

def compare (x y : IEEEFloat e m) : Option Ordering :=
  if x.isNaN || y.isNaN then none else some (Ord.compare x.orderKey y.orderKey)

end Aeneas.Std.IEEE.IEEEFloat
