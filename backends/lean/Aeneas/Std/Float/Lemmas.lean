module
public import Aeneas.Std.Float.Lemmas.Core
public import Aeneas.Std.Float.Lemmas.Rust
public import Aeneas.Std.Float.Lemmas.Agree
public import Aeneas.Std.Float.Lemmas.Platform
@[expose] public section

/-!
# Lemma library A (DESIGN.md §9 M4)

- `Core`: fields, signs, classification, order keys, comparison and rounding facts about
  `IEEEFloat e m`, for every format;
- `Rust`: the algebra of `FScalar ty` (NaN, comparisons without trichotomy, signs, casts,
  float → integer);
- `Agree`: `≐` (agreement of results) and determinacy;
- `Platform`: `usize`/`isize` casts whose values fit in 32 bits, which do not depend on the
  platform (so that witnesses evaluate them).
-/
