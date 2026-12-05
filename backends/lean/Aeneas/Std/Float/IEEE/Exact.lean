module
public import Aeneas.Std.Float.IEEE.Value
public import Aeneas.Std.Float.IEEE.Isqrt
public import Aeneas.Std.Float.IEEE.Round
@[expose] public section

/-!
# Exact operations on values before rounding

Each function computes the mathematically exact result of an IEEE operation as an `Ext`. The
special cases follow IEEE 754-2019 §6 (infinities, NaNs, signed zeros) and §7 (invalid
operation, division by zero). The last line of each function is the exact case.

Inputs are *exact* values (decoded bit patterns). `add` and `mul` keep results exact. `div` and
`sqrt` produce located results with the guard bits `round` needs for precision `p`. `fmod`'s
result is always exactly representable.
-/

namespace Aeneas.Std.IEEE.Ext

/-- The integer `±n`. -/
def signed (s : Bool) (n : Nat) : Int := if s then -(n : Int) else n

/-- The sign of an exact zero sum of operands with signs `sx` and `sy` (IEEE §6.3): the common
sign if they agree, otherwise `-` exactly when rounding towards negative. -/
def sumZeroSign (mode : Mode) (sx sy : Bool) : Bool := if sx == sy then sx else mode == .rdn

/-- The location of `r / d`, where `0 ≤ r < d`, within one unit. -/
def locOfRem (r d : Nat) : Loc :=
  if r = 0 then .exact
  else if 2 * r < d then .below
  else if 2 * r = d then .half
  else .above

def neg : Ext → Ext
  | .nan    => .nan
  | .inf s  => .inf (!s)
  | .zero s => .zero (!s)
  | .num x  => .num { x with sign := !x.sign }

/-- Exact sum. Both numbers are aligned to the smaller exponent and added as integers. -/
def add (mode : Mode) : Ext → Ext → Ext
  | .nan, _ | _, .nan => .nan
  | .inf sx, .inf sy => if sx == sy then .inf sx else .nan
  | .inf sx, _ => .inf sx
  | _, .inf sy => .inf sy
  | .zero sx, .zero sy => .zero (sumZeroSign mode sx sy)
  | .zero _, y => y
  | x, .zero _ => x
  | .num x, .num y =>
    let e0 := min x.ex y.ex
    let t := signed x.sign (x.mant <<< (x.ex - e0).toNat) + signed y.sign (y.mant <<< (y.ex - e0).toNat)
    ofDyadic (sumZeroSign mode false true) t e0

/-- Exact product. -/
def mul : Ext → Ext → Ext
  | .nan, _ | _, .nan => .nan
  | .inf _, .zero _ | .zero _, .inf _ => .nan
  | .inf sx, .inf sy | .inf sx, .num ⟨sy, _, _, _⟩ | .num ⟨sx, _, _, _⟩, .inf sy => .inf (sx != sy)
  | .zero sx, .zero sy | .zero sx, .num ⟨sy, _, _, _⟩ | .num ⟨sx, _, _, _⟩, .zero sy => .zero (sx != sy)
  | .num x, .num y => .num ⟨x.sign != y.sign, x.mant * y.mant, x.ex + y.ex, .exact⟩

/-- Exact fused multiply-add `x · y + z`: the exact product, then the exact sum, so the result is
rounded once. The sign rules for zeros and infinities are those of `mul` then `add`, as IEEE
§5.4.1 requires. -/
def fma (mode : Mode) (x y z : Ext) : Ext := add mode (mul x y) z

/-- Quotient located with `p + 2` guard bits. The dividend is scaled by `2^k` with
`k = p + 2 + log₂ y.mant`, so the integer quotient has at least `p + 2` bits. -/
def div (p : Nat) : Ext → Ext → Ext
  | .nan, _ | _, .nan => .nan
  | .inf _, .inf _ | .zero _, .zero _ => .nan
  | .inf sx, .zero sy | .inf sx, .num ⟨sy, _, _, _⟩ | .num ⟨sx, _, _, _⟩, .zero sy => .inf (sx != sy)
  | .zero sx, .inf sy | .zero sx, .num ⟨sy, _, _, _⟩ | .num ⟨sx, _, _, _⟩, .inf sy => .zero (sx != sy)
  | .num x, .num y =>
    let k := p + 2 + Nat.log2 y.mant
    let a := x.mant <<< k
    .num ⟨x.sign != y.sign, a / y.mant, x.ex - y.ex - k, locOfRem (a % y.mant) y.mant⟩

/-- Square root located with `p + 2` guard bits.
- The radicand is scaled by `2^k`, with `k ≥ 2(p + 2)` and `x.ex - k` even.
- With `s = ⌊√a⌋` and `r = a - s²`, the root lies in `[s, s + 1)`. Since `(s + ½)² = s² + s + ¼`,
  it is below the half exactly when `r ≤ s`, and it is never exactly on it.
- `sqrt (-0) = -0` (IEEE §5.4.1). -/
def sqrt (p : Nat) : Ext → Ext
  | .nan => .nan
  | .inf s => if s then .nan else .inf false
  | .zero s => .zero s
  | .num x =>
    if x.sign then .nan else
    let k0 := 2 * (p + 2)
    let k := if (x.ex - k0) % 2 = 0 then k0 else k0 + 1
    let a := x.mant <<< k
    let s := isqrt a
    let r := a - s * s
    let loc := if r = 0 then Loc.exact else if r ≤ s then .below else .above
    .num ⟨false, s, (x.ex - k) / 2, loc⟩

/-- The C `fmod` remainder `x - trunc(x / y) · y`, which Rust's `%` computes. The result is
exact, has the sign of `x`, and is always representable. -/
def fmod : Ext → Ext → Ext
  | .nan, _ | _, .nan => .nan
  | .inf _, _ | _, .zero _ => .nan
  | x, .inf _ => x
  | .zero s, _ => .zero s
  | .num x, .num y =>
    let e0 := min x.ex y.ex
    let r := (x.mant <<< (x.ex - e0).toNat) % (y.mant <<< (y.ex - e0).toNat)
    ofDyadic x.sign (signed x.sign r) e0

/-- Exact rounding to an integral value in the given mode (IEEE §5.9 roundToIntegral): values
that are already integers are unchanged, and a result of zero keeps the sign. -/
def roundToIntegral (mode : Mode) : Ext → Ext
  | .num x =>
    if 0 ≤ x.ex then .num x else
    let n := roundAt mode 0 x
    if n = 0 then .zero x.sign else .num ⟨x.sign, n, 0, .exact⟩
  | v => v

end Aeneas.Std.IEEE.Ext
