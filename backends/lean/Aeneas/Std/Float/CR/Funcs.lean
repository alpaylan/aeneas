module
public import Aeneas.Std.Float.CR.Ziv
public import Aeneas.Std.Float.CR.Trig
public import Aeneas.Std.Float.CR.Atan
public import Aeneas.Std.Float.CR.Hypot
public import Aeneas.Std.Float.IEEE.Arith
public import Aeneas.Std.Float.IEEE.Convert
@[expose] public section

/-!
# The reference functions on bit patterns

Each function handles the special operands (NaN, infinities, zeros) as C99 Annex F / IEEE 754
§9.2 prescribe, and otherwise rounds an enclosure of its exact value with `roundEnclosure`.
All are generic in the format, so `f16`, `f32`, `f64` and `f128` share one implementation, and
in the rounding mode: `.rne` is the correctly rounded function of `Libm.correctlyRounded`, and
`.rdn`/`.rup` bound the faithful set of robust witnesses (`CRSpec/Faithful.lean`). Exact
results (zeros, `1`, NaN) are the same in every mode.
-/

namespace Aeneas.Std.IEEE.CR

open IEEEFloat

variable {e m : Nat}

/-- The exact integer `±mant` of a decoded value. -/
def zOf (l : Located) : Int := Ext.signed l.sign l.mant

/-- `sin`: `sin ±0 = ±0`; `sin ±∞` and `sin NaN` are NaN. -/
def sin (mode : Mode) (x : IEEEFloat e m) : Rounded (IEEEFloat e m) :=
  match x.decode with
  | .nan | .inf _ => .ok qnan
  | .zero s => .ok (zero s)
  | .num l => roundEnclosure mode (trigEnclose .sin (zOf l) l.ex)

/-- `cos`: `cos ±0 = 1`; `cos ±∞` and `cos NaN` are NaN. -/
def cos (mode : Mode) (x : IEEEFloat e m) : Rounded (IEEEFloat e m) :=
  match x.decode with
  | .nan | .inf _ => .ok qnan
  | .zero _ => .ok (ofInt .rne 1)
  | .num l => roundEnclosure mode (trigEnclose .cos (zOf l) l.ex)

/-- `tan`: `tan ±0 = ±0`; `tan ±∞` and `tan NaN` are NaN. -/
def tan (mode : Mode) (x : IEEEFloat e m) : Rounded (IEEEFloat e m) :=
  match x.decode with
  | .nan | .inf _ => .ok qnan
  | .zero s => .ok (zero s)
  | .num l => roundEnclosure mode (tanEnclose (zOf l) l.ex)

/-- `±c · π/4`, rounded in `mode`. -/
def piQuartersR (mode : Mode) (s : Bool) (c : Nat) : Rounded (IEEEFloat e m) :=
  roundEnclosure mode (piQuarters s c)

/-- `atan2 y x` (C99 F.9.1.4): the argument of `x + i·y`, with the signed-zero and infinity
cases of the standard. -/
def atan2 (mode : Mode) (y x : IEEEFloat e m) : Rounded (IEEEFloat e m) :=
  match y.decode, x.decode with
  | .nan, _ | _, .nan => .ok qnan
  -- `y = ±0`: `±0` towards `+x` (and `x = +0`), `±π` towards `-x` (and `x = -0`)
  | .zero sy, .zero sx | .zero sy, .inf sx => if sx then piQuartersR mode sy 4 else .ok (zero sy)
  | .zero sy, .num lx => if lx.sign then piQuartersR mode sy 4 else .ok (zero sy)
  -- `y = ±∞`
  | .inf sy, .inf sx => piQuartersR mode sy (if sx then 3 else 1)
  | .inf sy, _ => piQuartersR mode sy 2
  -- `y` finite nonzero
  | .num ly, .inf sx => if sx then piQuartersR mode ly.sign 4 else .ok (zero ly.sign)
  | .num ly, .zero _ => piQuartersR mode ly.sign 2
  | .num ly, .num lx => roundEnclosure mode (atan2Enclose (zOf ly) ly.ex (zOf lx) lx.ex)

/-- `atan x = atan2 x 1`, which also gives `atan ±0 = ±0` and `atan ±∞ = ±π/2`. -/
def atan (mode : Mode) (x : IEEEFloat e m) : Rounded (IEEEFloat e m) :=
  atan2 mode x (ofInt .rne 1)

/-- `hypot x y` (C99 F.9.4.3): `√(x² + y²)`, rounded once. `hypot(±∞, y) = +∞` even for a NaN
`y` (and symmetrically); otherwise a NaN gives NaN; `hypot(x, ±0) = |x|` (and symmetrically). -/
def hypot (mode : Mode) (x y : IEEEFloat e m) : Rounded (IEEEFloat e m) :=
  match x.decode, y.decode with
  | .inf _, _ | _, .inf _ => .ok (inf false)
  | .nan, _ | _, .nan => .ok qnan
  | .zero _, _ => .ok y.abs
  | .num _, .zero _ => .ok x.abs
  | .num lx, .num ly => roundEnclosure mode (hypotEnclose (zOf lx) lx.ex (zOf ly) ly.ex)

end Aeneas.Std.IEEE.CR
