module
public import Aeneas.Std.Float.IEEE.Pow2
public import Aeneas.Std.Float.IEEE.Format
public import Aeneas.Std.Float.IEEE.Bits
public import Aeneas.Std.Float.IEEE.Value
public import Aeneas.Std.Float.IEEE.Decode
public import Aeneas.Std.Float.IEEE.Isqrt
public import Aeneas.Std.Float.IEEE.Log2
public import Aeneas.Std.Float.IEEE.Round
public import Aeneas.Std.Float.IEEE.Exact
public import Aeneas.Std.Float.IEEE.Arith
public import Aeneas.Std.Float.IEEE.Convert
public import Aeneas.Std.Float.IEEE.Compare

/-!
# IEEE-754 binary floating point, computable by the kernel (Rust-agnostic core)

See `experiments/semantic-diff/aeneas-floats/DESIGN.md` §2 in ephyra-mono for the design. The
layers are:
- `Format`, `Bits`: formats and bit patterns;
- `Value`, `Decode`: exact and located values;
- `Round`: the one rounding function;
- `Exact`: exact results of the operations;
- `Arith`, `Convert`, `Compare`: the IEEE operations.
-/
