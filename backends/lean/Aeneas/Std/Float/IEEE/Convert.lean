module
public import Aeneas.Std.Float.IEEE.Decode
public import Aeneas.Std.Float.IEEE.Exact
@[expose] public section

/-!
# Conversions: between formats, to and from integers, and to integral values

These are also `round` applied to an exact value, except `toInt`, which rounds to the quantum
`2^0` with `roundAt` and returns an unbounded integer. Saturation and NaN-to-zero are Rust
semantics and live in the Rust layer.
-/

namespace Aeneas.Std.IEEE

/-- The result of converting a float to an integer before any range policy is applied. -/
inductive IntResult where
  | nan
  | inf (sign : Bool)
  | int (z : Int)
deriving DecidableEq, Repr

namespace IEEEFloat

variable {e m : Nat}

/-- Convert to another format, rounding when the target is narrower. -/
def convert {e' m' : Nat} (mode : Mode) (x : IEEEFloat e m) : IEEEFloat e' m' :=
  round mode x.decode

/-- The integer `z`, rounded into the format. -/
def ofInt (mode : Mode) (z : Int) : IEEEFloat e m :=
  round mode (Ext.ofInt z)

/-- Round to an integral value in the format (IEEE roundToIntegral). Rust's `floor`, `ceil`,
`trunc`, `round` and `round_ties_even` use the modes `rdn`, `rup`, `rtz`, `rna` and `rne`. -/
def roundToIntegral (mode : Mode) (x : IEEEFloat e m) : IEEEFloat e m :=
  round mode (Ext.roundToIntegral mode x.decode)

/-- The value rounded to an integer in the given mode, with no range limit. -/
def toInt (mode : Mode) (x : IEEEFloat e m) : IntResult :=
  match x.decode with
  | .nan => .nan
  | .inf s => .inf s
  | .zero _ => .int 0
  | .num v => .int (Ext.signed v.sign (roundAt mode 0 v))

end IEEEFloat
end Aeneas.Std.IEEE
