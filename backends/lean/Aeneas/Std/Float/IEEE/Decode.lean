module
public import Aeneas.Std.Float.IEEE.Bits
public import Aeneas.Std.Float.IEEE.Value
@[expose] public section

/-!
# Decoding a bit pattern to its exact value
-/

namespace Aeneas.Std.IEEE.IEEEFloat

variable {e m : Nat}

/-- The exact value of a bit pattern. Finite nonzero values decode to an exact `Located` value:
- subnormals are `frac · 2^qmin`;
- normals are `(2^m + frac) · 2^(qmin + bexp - 1)`. -/
def decode (x : IEEEFloat e m) : Ext :=
  let s := x.sign
  let bexp := x.biasedExp
  let f := x.frac
  if bexp = expSpecial e then
    if f = 0 then .inf s else .nan
  else if bexp = 0 then
    if f = 0 then .zero s else .num ⟨s, f, qmin e m, .exact⟩
  else
    .num ⟨s, 2 ^ m + f, qmin e m + bexp - 1, .exact⟩

end Aeneas.Std.IEEE.IEEEFloat
