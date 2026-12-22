module
public import Aeneas.Std.Float.CR.Pi
@[expose] public section

/-!
# Enclosures of `sin` and `cos`

For an exact argument `x = z · 2^E`:

1. **Reduction.** `x = k · π/2 + r`. The integer `k` is any integer near `x / (π/2)` (correctness
   never depends on it); `r` is enclosed as `x - k · Π`, where `Π ∋ π/2` has
   `prec + log₂ |x| + 3` bits, so the absolute error of `r` stays near `2^-prec` for every
   `|x|`. When `r` is close to zero the enclosure is relatively wide and Ziv's loop asks again at
   a higher precision: no special treatment of "hard" arguments near multiples of `π/2`.
2. **Series.** With `|r| ≤ 1` (checked), `sin r = r · Σ (-1)ⁿ (r²)ⁿ/(2n+1)!` and
   `cos r = Σ (-1)ⁿ (r²)ⁿ/(2n)!` (alternating, decreasing terms).
3. **Quadrant.** `sin x` is `sin r, cos r, -sin r, -cos r` for `k ≡ 0, 1, 2, 3 (mod 4)`, and
   `cos x` is `cos r, -sin r, -cos r, sin r`.
-/

namespace Aeneas.Std.IEEE.CR

open Ival

/-- `sin r` for every `r ∈ R`, when `|r| ≤ 1`. -/
def sinSmall (prec : Nat) (R : Ival) : Ival := trim prec (R.mul (sinSeries.enclose prec R.sq))

/-- `cos r` for every `r ∈ R`, when `|r| ≤ 1`. -/
def cosSmall (prec : Nat) (R : Ival) : Ival := trim prec (cosSeries.enclose prec R.sq)

/-- The integer nearest to `(z · 2^E) / (H · 2^h)`, for `H > 0` (ties upward). -/
def roundQuot (z : Int) (E : Int) (H : Int) (h : Int) : Int :=
  let (num, den) := if h ≤ E then (shl z (E - h).toNat, H) else (z, shl H (h - E).toNat)
  fdiv (2 * num + den) (2 * den)

/-- `x = z · 2^E` as `k · π/2 + r`: the integer `k` and an enclosure of `r = x - k · π/2`. -/
def reduceHalfPi (prec : Nat) (z : Int) (E : Int) : Int × Ival :=
  let L : Int := ilog2 z + E
  if L < -1 then (0, point z E) else
  let halfPi := (piIval (prec + (L + 3).toNat)).scale (-1)
  let k := roundQuot z E halfPi.lo halfPi.ex
  (k, (point z E).sub (halfPi.mulInt k))

/-- Whether `|r| ≤ 1` for every `r ∈ R`. -/
def Ival.absLeOne (R : Ival) : Bool := R.leDyadic 1 0 && R.geDyadic (-1) 0

/-- Which of the two functions. -/
inductive Trig where
  | sin
  | cos
deriving DecidableEq, Repr

/-- An enclosure of `sin x` or `cos x` for `x = z · 2^E`. -/
def trigEnclose (f : Trig) (z : Int) (E : Int) (prec : Nat) : Option Ival :=
  let (k, R) := reduceHalfPi prec z E
  if !R.absLeOne then none else
  -- `sin x = sin (r + k·π/2)`; `cos x = sin (r + (k+1)·π/2)`
  let q : Int := (match f with | .sin => k | .cos => k + 1) % 4
  some <|
    if q = 0 then sinSmall prec R
    else if q = 1 then cosSmall prec R
    else if q = 2 then (sinSmall prec R).neg
    else (cosSmall prec R).neg

/-- An enclosure of `tan x = sin x / cos x` for `x = z · 2^E`: the quotient of the two
enclosures (none when the enclosure of `cos x` contains zero; `cos x ≠ 0` for every float `x`,
so a higher precision separates it). -/
def tanEnclose (z : Int) (E : Int) (prec : Nat) : Option Ival :=
  match trigEnclose .sin z E (prec + 4), trigEnclose .cos z E (prec + 4) with
  | some s, some c => div prec s c
  | _, _ => none

end Aeneas.Std.IEEE.CR
