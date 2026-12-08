module
public import Aeneas.Std.Float.CR.Ival
@[expose] public section

/-!
# Alternating series enclosures

`sin`, `cos` and `atan` near zero are alternating series in `u = t²`:

  `Σₙ (-1)ⁿ uⁿ / d n`, with `d n = (2n+1)!`, `(2n)!` or `2n+1`.

When the terms `uⁿ / d n` decrease (`u · d n ≤ d (n+1)`), the sum lies within the first omitted
term of every partial sum (Leibniz; `CRSpec/Series.lean` proves it from Mathlib's
`alternating_series_error_bound`). `AltSeries.enclose` evaluates a partial sum in interval
arithmetic, for every `u` of an interval at once, and widens it by an upper bound of the first
omitted term. The caller establishes that the terms decrease on its interval.

A series is given by its denominators, as a recurrence so that they are computed in one pass.
-/

namespace Aeneas.Std.IEEE.CR

/-- The alternating series `Σₙ (-1)ⁿ uⁿ / den n`, where `den 0 = d0` and
`den (n + 1) = step n (den n)`. -/
structure AltSeries where
  d0 : Nat
  step : Nat → Nat → Nat

namespace AltSeries

/-- The `n`-th denominator. -/
def den (s : AltSeries) : Nat → Nat
  | 0 => s.d0
  | n + 1 => s.step n (s.den n)

/-- The partial sum from term `n` on: `pw ⊇ uⁿ`, `d = den n`, `acc` the sum of the terms before
`n`. It stops at the first term below `2^-(prec+2)`, or after `fuel` more terms, and widens the
sum by that term. -/
def go (s : AltSeries) (prec : Nat) (U : Ival) : (fuel n d : Nat) → (pw acc : Ival) → Ival
  | fuel, n, d, pw, acc =>
    let t := pw.divNat prec d
    match fuel with
    | 0 => acc.widen t.hi t.ex
    | fuel + 1 =>
      if t.absLtPow2 (-((prec : Int) + 2)) then acc.widen t.hi t.ex
      else
        let acc := Ival.trim (prec + 4) (if n % 2 = 0 then acc.add t else acc.sub t)
        go s prec U fuel (n + 1) (s.step n d) (Ival.trim prec (pw.mul U)) acc

/-- An interval containing `Σₙ (-1)ⁿ uⁿ / den n` for every `u ∈ U`, when `0 ≤ U` and the terms
decrease on `U`. The error is about `2^-prec` for sums near 1. -/
def enclose (s : AltSeries) (prec : Nat) (U : Ival) : Ival :=
  s.go prec U prec 0 s.d0 (Ival.point 1) (Ival.point 0)

end AltSeries

/-- `sin t / t = Σ (-1)ⁿ (t²)ⁿ / (2n+1)!`. The terms decrease for `t² ≤ 6`. -/
def sinSeries : AltSeries := ⟨1, fun n d => d * ((2 * n + 2) * (2 * n + 3))⟩

/-- `cos t = Σ (-1)ⁿ (t²)ⁿ / (2n)!`. The terms decrease for `t² ≤ 2`. -/
def cosSeries : AltSeries := ⟨1, fun n d => d * ((2 * n + 1) * (2 * n + 2))⟩

/-- `atan t / t = Σ (-1)ⁿ (t²)ⁿ / (2n+1)`, for `|t| < 1`. The terms decrease for `t² ≤ 1`. -/
def atanSeries : AltSeries := ⟨1, fun n _ => 2 * n + 3⟩

end Aeneas.Std.IEEE.CR
