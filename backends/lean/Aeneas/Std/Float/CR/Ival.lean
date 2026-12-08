module
public import Aeneas.Std.Float.IEEE.Log2
public import Aeneas.Std.Float.IEEE.Isqrt
@[expose] public section

/-!
# Dyadic interval arithmetic, computable by the kernel

The correctly rounded reference libm (`CR/`) encloses each function value in an interval with
dyadic endpoints, then rounds once the interval is narrow enough (`Ziv.lean`).

`Ival` is the closed interval `[lo · 2^ex, hi · 2^ex]`. Its endpoints share one exponent, so
every operation is integer arithmetic on `lo` and `hi`; the exponent floats, so precision is
relative, and tiny or huge values cost no more than values near 1.

- `add`, `neg`, `sub`, `mul`, `sq` and `scale` are exact.
- `trim prec` rounds outward to `prec`-bit endpoints. It is the only place precision is lost
  besides `divNat`, `inv` and `sqrt`, which round outward too.
- No operation needs `lo ≤ hi`: an interval with `lo > hi` contains nothing, and every
  enclosure statement (`CRSpec/Ival.lean`) is about the reals an interval contains.

Everything is `Nat`/`Int` arithmetic that the kernel accelerates with GMP. Powers of two are
`Nat` shifts (`pow2`), never `Int` powers, which the kernel would unfold one factor at a time.
-/

namespace Aeneas.Std.IEEE.CR

/-- The core's `log2Search` with every power of two written as a shift (`1 <<< j`). Compiled
code evaluates `2 ^ j` with a GMP power and an allocation even for small `j`; a shift of a small
number stays a machine integer. The kernel accelerates both. -/
def log2SearchShl : (j n acc : Nat) → Nat
  | 0, _, acc => acc
  | j + 1, n, acc =>
    if n >>> (1 <<< j) = 0 then log2SearchShl j n acc
    else log2SearchShl j (n >>> (1 <<< j)) (acc + (1 <<< j))

theorem log2SearchShl_eq : ∀ j n acc, log2SearchShl j n acc = log2Search j n acc
  | 0, _, _ => rfl
  | j + 1, n, acc => by
    simp only [log2SearchShl, log2Search, Nat.one_shiftLeft]
    split <;> exact log2SearchShl_eq j _ _

/-- `⌊log₂ n⌋` (`0` for `n = 0`), equal to `Nat.log2` (`fastLog2_eq`). The core's `log2` always
runs a 64-step binary search; here the search first finds the smallest `j` with `n < 2^(2^j)`,
then searches below it. Both phases take `O(log log n)` shifts of machine-size amounts, in the
kernel and in compiled code. -/
def fastLog2Up (n : Nat) : (fuel j : Nat) → Nat
  | 0, _ => Nat.log2 n
  | fuel + 1, j => if n >>> (1 <<< j) = 0 then log2SearchShl j n 0 else fastLog2Up n fuel (j + 1)

def fastLog2 (n : Nat) : Nat := fastLog2Up n 64 0

theorem fastLog2Up_eq (n : Nat) : ∀ fuel j, fastLog2Up n fuel j = Nat.log2 n
  | 0, _ => rfl
  | fuel + 1, j => by
    unfold fastLog2Up
    split
    · next h =>
      rw [log2SearchShl_eq]
      exact log2Search_eq_of_shift j n (by rwa [Nat.one_shiftLeft] at h)
    · exact fastLog2Up_eq n fuel (j + 1)

theorem fastLog2_eq (n : Nat) : fastLog2 n = Nat.log2 n := fastLog2Up_eq n 64 0

/-- `2^k` as an integer. -/
def pow2 (k : Nat) : Int := ((1 <<< k : Nat) : Int)

/-- `z · 2^k`. -/
def shl (z : Int) (k : Nat) : Int := z * pow2 k

/-- `⌊z / d⌋` for `d > 0` (`Int` division is Euclidean, which is the floor for positive `d`). -/
def fdiv (z d : Int) : Int := z / d

/-- `⌈z / d⌉` for `d > 0`. -/
def cdiv (z d : Int) : Int := -((-z) / d)

/-- The binary logarithm of `|z|` (`0` for `z = 0`). -/
def ilog2 (z : Int) : Nat := fastLog2 z.natAbs

/-- `⌈√n⌉`. -/
def isqrtCeil (n : Nat) : Nat := let r := isqrt n; if r * r = n then r else r + 1

/-- The closed interval `[lo · 2^ex, hi · 2^ex]`. -/
structure Ival where
  lo : Int
  hi : Int
  ex : Int
deriving DecidableEq, Repr, Inhabited

namespace Ival

/-- The single dyadic `z · 2^ex`. -/
def point (z : Int) (ex : Int := 0) : Ival := ⟨z, z, ex⟩

def neg (a : Ival) : Ival := ⟨-a.hi, -a.lo, a.ex⟩

/-- The same interval with endpoints at the exponent `e0 ≤ a.ex` (exact). -/
def align (a : Ival) (e0 : Int) : Ival :=
  let k := (a.ex - e0).toNat
  ⟨shl a.lo k, shl a.hi k, e0⟩

def add (a b : Ival) : Ival :=
  let e0 := min a.ex b.ex
  let a := a.align e0
  let b := b.align e0
  ⟨a.lo + b.lo, a.hi + b.hi, e0⟩

def sub (a b : Ival) : Ival := add a b.neg

def mul (a b : Ival) : Ival :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4), a.ex + b.ex⟩

/-- `{x² | x ∈ a}`: tighter than `mul a a` when `a` contains zero. -/
def sq (a : Ival) : Ival :=
  let l := a.lo * a.lo
  let h := a.hi * a.hi
  if 0 ≤ a.lo then ⟨l, h, 2 * a.ex⟩
  else if a.hi ≤ 0 then ⟨h, l, 2 * a.ex⟩
  else ⟨0, max l h, 2 * a.ex⟩

/-- `a · 2^k` (exact). -/
def scale (a : Ival) (k : Int) : Ival := ⟨a.lo, a.hi, a.ex + k⟩

/-- `a · z` for an integer `z` (exact). -/
def mulInt (a : Ival) (z : Int) : Ival := mul a (point z)

/-- Round outward to endpoints of at most `prec + 1` bits. -/
def trim (prec : Nat) (a : Ival) : Ival :=
  let L := fastLog2 (max a.lo.natAbs a.hi.natAbs)
  if L ≤ prec then a else
  let k := L - prec
  ⟨fdiv a.lo (pow2 k), cdiv a.hi (pow2 k), a.ex + k⟩

/-- `a / n` for a positive integer `n`, rounded outward to `prec + 1` bits. -/
def divNat (prec : Nat) (a : Ival) (n : Nat) : Ival :=
  let s := prec + fastLog2 n + 1
  trim prec ⟨fdiv (shl a.lo s) n, cdiv (shl a.hi s) n, a.ex - s⟩

/-- `{1/x | x ∈ a}` for `a > 0`, rounded outward to `prec + 1` bits. -/
def invPos (prec : Nat) (a : Ival) : Ival :=
  let s := prec + ilog2 a.hi + 2
  trim prec ⟨fdiv (pow2 s) a.hi, cdiv (pow2 s) a.lo, -a.ex - s⟩

/-- `{1/x | x ∈ a}`, rounded outward to `prec + 1` bits, when `a` lies on one side of zero. -/
def inv (prec : Nat) (a : Ival) : Option Ival :=
  if 0 < a.lo then some (invPos prec a)
  else if a.hi < 0 then some (invPos prec a.neg).neg
  else none

/-- `{x / y | x ∈ a, y ∈ b}`, when `b` lies on one side of zero. -/
def div (prec : Nat) (a b : Ival) : Option Ival :=
  (inv prec b).map fun ib => trim prec (mul a ib)

/-- `{√x | x ∈ a}` for `a ≥ 0`, rounded outward to about `prec` bits. -/
def sqrt (prec : Nat) (a : Ival) : Option Ival :=
  if a.lo < 0 then none else
  let k0 := 2 * prec + 2
  let k := if (a.ex - k0) % 2 = 0 then k0 else k0 + 1
  some (trim prec ⟨isqrt (shl a.lo k).toNat, isqrtCeil (shl a.hi k).toNat, (a.ex - k) / 2⟩)

/-- The interval widened by `±r · 2^ex'` for `r ≥ 0`: the error bound of a series. -/
def widen (a : Ival) (r : Int) (ex' : Int) : Ival := add a ⟨-r, r, ex'⟩

/-- Whether every element is below `2^k` in magnitude (a cheap, exact test). -/
def absLtPow2 (a : Ival) (k : Int) : Bool :=
  -- |x| < 2^k  ⇐  max(|lo|, |hi|) < 2^(k - ex)
  let b := max a.lo.natAbs a.hi.natAbs
  if k - a.ex < 0 then b = 0 else b < 2 ^ (k - a.ex).toNat

/-- Whether every element is `≤ n · 2^k` (exact). -/
def leDyadic (a : Ival) (n : Int) (k : Int) : Bool :=
  let e0 := min a.ex k
  shl a.hi (a.ex - e0).toNat ≤ shl n (k - e0).toNat

/-- Whether every element is `≥ n · 2^k` (exact). -/
def geDyadic (a : Ival) (n : Int) (k : Int) : Bool :=
  let e0 := min a.ex k
  shl n (k - e0).toNat ≤ shl a.lo (a.ex - e0).toNat

end Ival
end Aeneas.Std.IEEE.CR
