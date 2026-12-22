module
public import Aeneas.Std.Float.CR.Series
@[expose] public section

/-!
# Enclosures of π

Machin's formula `π = 16 · atan(1/5) - 4 · atan(1/239)`, with both arctangents by the alternating
series of `Series.lean` (terms shrink by 25 and 57,121 per step). Up to 2,040 bits the value
comes from a cached evaluation of the same formula (`piTable`), so neither compiled code nor
the kernel recomputes the series on every call.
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

/-- An enclosure of π by Machin's formula, with about `prec` correct bits. -/
def piMachin (prec : Nat) : Ival :=
  let q := prec + 8
  match atanInv q 5, atanInv q 239 with
  | some a, some b => trim prec ((a.mulInt 16).sub (b.mulInt 4))
  | _, _ => ⟨3, 4, 0⟩  -- unreachable: `1/5` and `1/239` pass `atanSmall`'s check

/-- `piMachin piTableBits`, cached: a 2049-bit enclosure of π. The kernel checks that it is
exactly Machin's enclosure (`piTable_eq`, `CRSpec/Pi.lean`), so it needs no trust of its own. -/
def piTable : Ival :=
  ⟨50763434429823703141085322590076158163032399096130816327134180611270739679038131809123861970975131471260684737408234060876742190838745219274061025048845231234136148410311444604554192918702297959809128216170781389312847013812749872750274650041183009144583521632294518996531883338553737214586176414455965584933129379474747808392433032576309945590584603359054260866543918929486383805924215982747035136255123252119828736134723149397165643360162699752374292974151421555939481822911026769138419707577501643119472226283015793622652706604535623136902831581637275314074553942039263472515423713366344495524733341031029964109001,
   50763434429823703141085322590076158163032399096130816327134180611270739679038131809123861970975131471260684737408234060876742190838745219274061025048845231234136148410311444604554192918702297959809128216170781389312847013812749872750274650041183009144583521632294518996531883338553737214586176414455965584933129379474747808392433032576309945590584603359054260866543918929486383805924215982747035136255123252119828736134723149397165643360162699752374292974151421555939481822911026769138419707577501643119472226283015793622652706604535623136902831581637275314074553942039263472515423713366344495524733341031029964109002,
   -2047⟩

/-- The precision of `piTable`. -/
def piTableBits : Nat := 2048

/-- An enclosure of π with about `prec` correct bits: the cached table rounded outward, or
Machin's formula beyond the table's precision. -/
def piIval (prec : Nat) : Ival :=
  if prec + 8 ≤ piTableBits then trim prec piTable else piMachin prec

end Aeneas.Std.IEEE.CR
