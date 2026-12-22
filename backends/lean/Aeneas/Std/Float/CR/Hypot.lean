module
public import Aeneas.Std.Float.CR.Ziv
public import Aeneas.Std.Float.IEEE.Isqrt
@[expose] public section

/-!
# Enclosures of square roots, and so of `hypot`

`Ival.sqrtNonneg prec a` encloses `{√v | v ∈ a}` for `a ≥ 0`. It shifts the endpoints up by
`2·prec` bits (plus one, to make the exponent even) and takes integer square roots: `⌊√L⌋` for the
lower endpoint and `⌈√H⌉` for the upper one. Both are exact integer operations (`isqrt`, which
the kernel reduces), so a point interval whose value is a perfect square stays a point, and the
Ziv loop decides every exact `hypot` at the first try.

`hypot x y = √(x² + y²)` for finite nonzero `x`, `y`: `x² + y²` is an exact dyadic (`sq`, `add`),
so the only enclosure step is the square root.
-/

namespace Aeneas.Std.IEEE.CR

/-- `⌈√n⌉`. -/
def isqrtCeil (n : Nat) : Nat :=
  let s := isqrt n
  if s * s = n then s else s + 1

namespace Ival

/-- `{√v | v ∈ a}` for `a.lo ≥ 0` (`none` otherwise), with endpoints at the exponent
`⌊a.ex / 2⌋ - prec`: about `prec` more bits than the integer root of `a`'s endpoints. -/
def sqrtNonneg (prec : Nat) (a : Ival) : Option Ival :=
  if a.lo < 0 then none else
  let q := a.ex / 2 - prec
  let s := (a.ex - 2 * q).toNat
  some ⟨isqrt (a.lo.toNat <<< s), isqrtCeil (a.hi.toNat <<< s), q⟩

end Ival

open Ival

/-- `√(x² + y²)` for exact `x = xz · 2^xe`, `y = yz · 2^ye`. -/
def hypotEnclose (xz xe yz ye : Int) (prec : Nat) : Option Ival :=
  (((point xz xe).sq).add ((point yz ye).sq)).sqrtNonneg (prec + 2)

end Aeneas.Std.IEEE.CR
