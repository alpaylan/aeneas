module
public import Aeneas.Std.Float.IEEE.Format
@[expose] public section

/-!
# IEEE-754 binary values as bit patterns

`IEEEFloat e m` is a bit pattern of width `1 + e + m`, laid out as sign | biased exponent |
trailing significand. This is the representation Rust exposes through `to_bits`/`from_bits`.

The derived `DecidableEq` is *representation* equality: `-0 ≠ +0`, and two NaNs are equal iff
their bits are. IEEE equality is `compare` in `Compare.lean`.
-/

namespace Aeneas.Std.IEEE

structure IEEEFloat (e m : Nat) where
  bits : BitVec (1 + e + m)
deriving DecidableEq, Repr

namespace IEEEFloat

variable {e m : Nat}

/-- The value with the given bit pattern (taken modulo `2^(1+e+m)`). -/
def ofBits (n : Nat) : IEEEFloat e m := ⟨BitVec.ofNat _ n⟩

def toNat (x : IEEEFloat e m) : Nat := x.bits.toNat

/-! ## Fields -/

def sign (x : IEEEFloat e m) : Bool := (x.toNat >>> (e + m)) % 2 == 1

def biasedExp (x : IEEEFloat e m) : Nat := (x.toNat >>> m) % 2 ^ e

/-- The trailing significand field. -/
def frac (x : IEEEFloat e m) : Nat := x.toNat % 2 ^ m

/-- The value with the given fields. `bexp` and `frac` are taken modulo their field widths. -/
def ofFields (s : Bool) (bexp frac : Nat) : IEEEFloat e m :=
  ofBits ((if s then 2 ^ (e + m) else 0) + (bexp % 2 ^ e) * 2 ^ m + frac % 2 ^ m)

/-- The all-ones biased exponent, used by infinities and NaNs. -/
def expSpecial (e : Nat) : Nat := 2 ^ e - 1

/-! ## Classification -/

def isNaN (x : IEEEFloat e m) : Bool := x.biasedExp == expSpecial e && x.frac != 0
def isInf (x : IEEEFloat e m) : Bool := x.biasedExp == expSpecial e && x.frac == 0
def isFinite (x : IEEEFloat e m) : Bool := x.biasedExp != expSpecial e
def isZero (x : IEEEFloat e m) : Bool := x.biasedExp == 0 && x.frac == 0
def isSubnormal (x : IEEEFloat e m) : Bool := x.biasedExp == 0 && x.frac != 0
def isNormal (x : IEEEFloat e m) : Bool := x.biasedExp != 0 && x.biasedExp != expSpecial e

/-- The quiet bit is the most significant bit of the trailing significand. -/
def isQuiet (x : IEEEFloat e m) : Bool := x.isNaN && (x.frac >>> (m - 1)) % 2 == 1
def isSignaling (x : IEEEFloat e m) : Bool := x.isNaN && (x.frac >>> (m - 1)) % 2 == 0

/-! ## Constants -/

def zero (s : Bool) : IEEEFloat e m := ofFields s 0 0
def inf (s : Bool) : IEEEFloat e m := ofFields s (expSpecial e) 0

/-- The positive quiet NaN with an all-zero payload, which Rust calls the "preferred NaN".
The core returns it for every NaN result; the Rust layer replaces it by its own NaN value. -/
def qnan : IEEEFloat e m := ofFields false (expSpecial e) (2 ^ (m - 1))

def maxFinite (s : Bool) : IEEEFloat e m := ofFields s (expSpecial e - 1) (2 ^ m - 1)
def minNormal (s : Bool) : IEEEFloat e m := ofFields s 1 0
def minSubnormal (s : Bool) : IEEEFloat e m := ofFields s 0 1

/-! ## Bitwise sign operations (exact on every value, NaNs included) -/

def neg (x : IEEEFloat e m) : IEEEFloat e m := ofFields (!x.sign) x.biasedExp x.frac
def abs (x : IEEEFloat e m) : IEEEFloat e m := ofFields false x.biasedExp x.frac
def copySign (x y : IEEEFloat e m) : IEEEFloat e m := ofFields y.sign x.biasedExp x.frac

end IEEEFloat
end Aeneas.Std.IEEE
