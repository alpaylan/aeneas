module
public import Aeneas.Std.Float.Rust
public import Aeneas.Std.Float.Rust.Result
public import Aeneas.Std.Float.Specs.Derive
public import Aeneas.Std.Float.Specs.Outcome
public meta import Aeneas.Tactic.Step.Init
@[expose] public section

/-!
# The `step` specs of the Rust float layer (`Float/Rust/*`)

Derived (`Specs/Derive.lean`): every pure function `f` gets `lift (f xs) ⦃ y => y = f xs ⦄`,
the form `step_pure_def` gives, so a pure call in extracted code (`lift (FScalar.sqrt x)`) steps
to a named value about which the lemma library (`Lemmas/Rust.lean`) and `float_eval` speak.
The `Outcome`-valued functions have the handwritten specs of `Specs/Outcome.lean`; `min` and
`max`, defined as `minimumNumberNsz` and `maximumNumberNsz`, inherit theirs, and so does
`Result.choose` from `choose`.
-/

namespace Aeneas.Std

derive_float_specs Aeneas.Std.Float.Rust.Ty Aeneas.Std.Float.Rust.Nondet Aeneas.Std.Float.Rust.Arith
  Aeneas.Std.Float.Rust.Cmp Aeneas.Std.Float.Rust.Casts Aeneas.Std.Float.Rust.Intrinsics
  Aeneas.Std.Float.Rust.Bits Aeneas.Std.Float.Rust.Consts Aeneas.Std.Float.Rust.Methods
  Aeneas.Std.Float.Rust.Libm Aeneas.Std.Float.Rust.Result

end Aeneas.Std
