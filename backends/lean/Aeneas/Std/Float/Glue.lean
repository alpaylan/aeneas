module
public import Aeneas.Std.Float.Rust
public import Aeneas.Std.Float.Rust.Result
public import Aeneas.Std.Float.Glue.Casts

/-!
# The float layer as Aeneas's extraction uses it (layer 3 of DESIGN.md §3)

Extracted code refers to the Rust float layer directly: the types `F16` … `F128`, the operators
`FScalar.add`, `FScalar.lt`, `FScalar.neg`, … and literals `FScalar.lit .F64 0x…`. This module
adds what extraction needs on top of it:
- `Casts`: `as` casts between floats and `UScalar`/`IScalar`.
-/
