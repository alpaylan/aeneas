module
public import Aeneas.Std.Float.Rust
public import Aeneas.Std.Float.Rust.Result
public import Aeneas.Std.Float.Glue.Casts
public import Aeneas.Std.Float.Glue.Consts
public import Aeneas.Std.Float.Glue.Libm
public import Aeneas.Std.Float.Glue.Methods
public import Aeneas.Std.Float.Glue.Traits

/-!
# The float layer as Aeneas's extraction uses it (layer 3 of DESIGN.md §3)

Extracted code refers to the Rust float layer directly: the types `F16` … `F128`, the operators
`FScalar.add`, `FScalar.lt`, `FScalar.neg`, … and literals `FScalar.lit .F64 0x…`. This module
adds what extraction needs on top of it:
- `Casts`: `as` casts between floats and `UScalar`/`IScalar`, and the methods of `FloatToInt`;
- `Methods`, `Libm`, `Consts`, `Traits`: the inherent methods, constants and trait
  implementations of `f32` and `f64`, with the `rust_fun`/`rust_const`/`rust_trait_impl`
  patterns that map Rust's items to them.
-/
