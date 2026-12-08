module
public import Aeneas.Std.Float.Specs.Derive
public import Aeneas.Std.Float.Specs.Outcome
public import Aeneas.Std.Float.Specs.Rust
public import Aeneas.Std.Float.Specs.Glue
@[expose] public section

/-!
# `step` specs for the float library (DESIGN.md §9 M4)

- `Derive`: the derivation rules and the commands `derive_float_specs`,
  `derive_float_specs_at`, `float_spec_coverage`;
- `Outcome`: the handwritten specs of the operations Rust does not determine (classes D, E);
- `Rust`, `Glue`: the specs of every function of the Rust float layer and of the glue.

The check below fails the build if a function of either layer has no spec.
-/

float_spec_coverage Aeneas.Std.Float.Rust.Ty Aeneas.Std.Float.Rust.Nondet
  Aeneas.Std.Float.Rust.Arith Aeneas.Std.Float.Rust.Cmp Aeneas.Std.Float.Rust.Casts
  Aeneas.Std.Float.Rust.Intrinsics Aeneas.Std.Float.Rust.Bits Aeneas.Std.Float.Rust.Consts
  Aeneas.Std.Float.Rust.Methods Aeneas.Std.Float.Rust.Libm Aeneas.Std.Float.Rust.Result
  Aeneas.Std.Float.Glue.Casts Aeneas.Std.Float.Glue.Consts Aeneas.Std.Float.Glue.Libm
  Aeneas.Std.Float.Glue.Methods Aeneas.Std.Float.Glue.Traits
