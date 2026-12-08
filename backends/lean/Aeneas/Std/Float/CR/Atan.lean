module
public import Aeneas.Std.Float.CR.Pi
@[expose] public section

/-!
# Enclosures of `atan2` (and so `atan`)

For finite nonzero `x`, `y`, `atan2 y x` is the argument of `x + i·y`. With `a = |y|`, `b = |x|`:

- `θ₀ = atan (a/b)` if `a ≤ b`, and `θ₀ = π/2 - atan (b/a)` otherwise, so the series argument is
  in `[0, 1]`;
- `θ = θ₀` if `x > 0`, and `θ = π - θ₀` if `x < 0`;
- the result is `θ` with the sign of `y`.

`atan t` for `t ∈ [0, 1]` uses the series directly when `t ≤ 1/2`, and otherwise
`atan t = π/4 + atan ((t - 1)/(t + 1))`, whose argument is in `[-1/3, 0]`.
-/

namespace Aeneas.Std.IEEE.CR

open Ival

/-- `atan t` for every `t ∈ T`, when `0 ≤ T ≤ 1` (checked). -/
def atanUnit (prec : Nat) (T : Ival) : Option Ival :=
  if T.lo < 0 || !T.leDyadic 1 0 then none
  else if T.leDyadic 1 (-1) then atanSmall prec T
  else do
    let W ← div (prec + 4) (T.sub (point 1)) (T.add (point 1))
    let w ← atanSmall prec W
    some (trim prec ((piIval (prec + 2)).scale (-2) |>.add w))

/-- `atan (a / b)` for `a, b > 0`: by the series of `a/b` when `a ≤ b` (`aLeB`), and as
`π/2 - atan (b/a)` otherwise, so the series argument is always in `[0, 1]`. -/
def atanRatio (p : Nat) (a b : Ival) (aLeB : Bool) : Option Ival :=
  if aLeB then (div p a b).bind (atanUnit p)
  else ((div p b a).bind (atanUnit p)).map fun t => ((piIval p).scale (-1)).sub t

/-- `atan2 y x` for exact nonzero `y = yz · 2^ye`, `x = xz · 2^xe`. -/
def atan2Enclose (yz ye xz xe : Int) (prec : Nat) : Option Ival :=
  let a := point yz.natAbs ye
  let b := point xz.natAbs xe
  let p := prec + 4
  (atanRatio p a b (a.leDyadic xz.natAbs xe)).map fun θ₀ =>
    let θ := if 0 < xz then θ₀ else (piIval p).sub θ₀
    trim prec (if yz < 0 then θ.neg else θ)

/-- `c · π / 4` for `c ∈ {1, 2, 3, 4}`, with the sign `s`: the special values of `atan2`. -/
def piQuarters (s : Bool) (c : Nat) (prec : Nat) : Option Ival :=
  let v := ((piIval (prec + 4)).mulInt c).scale (-2)
  some (if s then v.neg else v)

end Aeneas.Std.IEEE.CR
