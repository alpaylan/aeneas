module
public import Aeneas.Std.Float.CR.Series
@[expose] public section

/-!
# Enclosures of π

Machin's formula `π = 16 · atan(1/5) - 4 · atan(1/239)`, with both arctangents by the alternating
series of `Series.lean` (terms shrink by 25 and 57,121 per step).
-/

namespace Aeneas.Std.IEEE.CR

open Ival

/-- `atan t` for every `t ∈ T`, by the series, when `t² ≤ 1/4` (checked; `none` otherwise). -/
def atanSmall (prec : Nat) (T : Ival) : Option Ival :=
  let U := T.sq
  if U.leDyadic 1 (-2) then some (trim prec (T.mul (atanSeries.enclose prec U))) else none

/-- `atan (1/n)` for `n ≥ 2`. -/
def atanInv (prec : Nat) (n : Nat) : Option Ival :=
  atanSmall prec ((point 1).divNat (prec + 4) n)

/-- An enclosure of π, with about `prec` correct bits. -/
def piIval (prec : Nat) : Ival :=
  let q := prec + 8
  match atanInv q 5, atanInv q 239 with
  | some a, some b => trim prec ((a.mulInt 16).sub (b.mulInt 4))
  | _, _ => ⟨3, 4, 0⟩  -- unreachable: `1/5` and `1/239` pass `atanSmall`'s check

end Aeneas.Std.IEEE.CR
