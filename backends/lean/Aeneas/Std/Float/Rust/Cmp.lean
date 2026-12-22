module
public import Aeneas.Std.Float.Rust.Ty
@[expose] public section

/-!
# Comparisons (`PartialEq`, `PartialOrd`; class C of DESIGN.md §6)

The primitive `==`, `!=`, `<`, `<=`, `>`, `>=` and `partial_cmp` are IEEE comparisons: `-0.0 ==
+0.0`, and a NaN is unordered with everything, itself included. They only ask whether an operand
is a NaN, so they are pure and deterministic. `total_cmp` reads bits and is in `Bits.lean`.
-/

namespace Aeneas.Std.FScalar

open IEEE

variable {ty : FScalarTy}

/-- `x.partial_cmp(&y)`: `None` when either operand is a NaN. -/
def partialCmp (x y : FScalar ty) : Option Ordering := IEEEFloat.compare x.toCore y.toCore

/-- `x == y`. -/
def eq (x y : FScalar ty) : Bool := partialCmp x y == some .eq

/-- `x != y` (true when either is a NaN). -/
def ne (x y : FScalar ty) : Bool := !eq x y

/-- `x < y`. -/
def lt (x y : FScalar ty) : Bool := partialCmp x y == some .lt

/-- `x <= y`. -/
def le (x y : FScalar ty) : Bool := lt x y || eq x y

/-- `x > y`. -/
def gt (x y : FScalar ty) : Bool := partialCmp x y == some .gt

/-- `x >= y`. -/
def ge (x y : FScalar ty) : Bool := gt x y || eq x y

end Aeneas.Std.FScalar
