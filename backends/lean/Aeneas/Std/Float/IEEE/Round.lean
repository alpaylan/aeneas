module
public import Aeneas.Std.Float.IEEE.Bits
public import Aeneas.Std.Float.IEEE.Value
public import Aeneas.Std.Float.IEEE.Log2
@[expose] public section

/-!
# The rounding function

`round mode : Ext → IEEEFloat e m` is the only place where results are rounded. Every operation
of the core is `round mode` applied to its exact or located result.

It is built from one step, `roundAt mode q`, which rounds a located value to an integer multiple
of `2^q`. `round` picks `q` from the target format. `roundToIntegral` and `toInt` (in
`Convert.lean`) use `q = 0`.
-/

namespace Aeneas.Std.IEEE

/-- Divide `n` by `2^k`, keeping the quotient and the location of the remainder. `loc` is the
location of the original value relative to `n`; it only matters when the dropped bits are all
zero, or exactly a half. -/
def shiftLoc (n k : Nat) (loc : Loc) : Nat × Loc :=
  if k = 0 then (n, loc) else
  let q := n >>> k
  let r := n % 2 ^ k
  let half := 2 ^ (k - 1)
  let loc' :=
    if r = 0 then (if loc = .exact then Loc.exact else .below)
    else if r < half then .below
    else if r = half then (if loc = .exact then .half else .above)
    else .above
  (q, loc')

/-- Whether rounding the magnitude `n`, with the dropped part at `loc`, goes up to `n + 1`.
`sign` is the sign of the value; it matters for the directed modes. -/
def roundsUp (mode : Mode) (sign : Bool) (n : Nat) (loc : Loc) : Bool :=
  match mode, loc with
  | _,    .exact => false
  | .rne, .below => false
  | .rne, .half  => n % 2 == 1
  | .rne, .above => true
  | .rna, .below => false
  | .rna, _      => true
  | .rtz, _      => false
  | .rup, _      => !sign
  | .rdn, _      => sign

/-- The magnitude of `x` rounded to an integer multiple of `2^q`: the result is
`(-1)^x.sign · roundAt mode q x · 2^q`.
Precondition: `x.ex ≤ q`, or `x.loc = exact` (then the value is shifted left exactly). -/
def roundAt (mode : Mode) (q : Int) (x : Located) : Nat :=
  if x.ex ≤ q then
    let (n, loc) := shiftLoc x.mant (q - x.ex).toNat x.loc
    if roundsUp mode x.sign n loc then n + 1 else n
  else
    x.mant <<< (x.ex - q).toNat

namespace IEEEFloat

variable {e m : Nat}

/-- The result of an overflow (IEEE 754-2019 §7.4): infinity, or the largest finite value when
the mode rounds towards zero for that sign. -/
def overflow (mode : Mode) (s : Bool) : IEEEFloat e m :=
  match mode with
  | .rne | .rna => inf s
  | .rtz        => maxFinite s
  | .rup        => if s then maxFinite s else inf s
  | .rdn        => if s then inf s else maxFinite s

/-- The quantum of a value whose leading bit has exponent `lead`: that of precision `m + 1`, but
never below the subnormal quantum. -/
def quantum (lead : Int) : Int := max (lead - m) (qmin e m)

/-- Encode `(-1)^s · n · 2^q`, a magnitude already rounded at the quantum `q = quantum lead`.
- A carry to `2^(m+1)` renormalises to the next binade.
- A magnitude below `2^m` is subnormal (or zero, keeping the sign).
- A biased exponent past the largest finite one overflows, as the mode says. -/
def encode (mode : Mode) (s : Bool) (n : Nat) (q : Int) : IEEEFloat e m :=
  let (n, q) := if n = 2 ^ (m + 1) then (2 ^ m, q + 1) else (n, q)
  if n < 2 ^ m then
    ofFields s 0 n
  else
    let bexp := (q - qmin e m + 1).toNat
    if bexp ≥ expSpecial e then overflow mode s
    else ofFields s bexp (n - 2 ^ m)

/-- Round a located value into the format: pick the quantum from the leading bit, round to it
with `roundAt`, and encode.

Precondition: `x.mant > 0` and `x.Guarded (m + 1)`. -/
def roundLocated (mode : Mode) (x : Located) : IEEEFloat e m :=
  let q := quantum (e := e) (m := m) ((log2 x.mant : Int) + x.ex)
  encode mode x.sign (roundAt mode q x) q

/-- **The** rounding function. NaN results are the canonical quiet NaN. -/
def round (mode : Mode) : Ext → IEEEFloat e m
  | .nan    => qnan
  | .inf s  => inf s
  | .zero s => zero s
  | .num x  => roundLocated mode x

end IEEEFloat
end Aeneas.Std.IEEE
