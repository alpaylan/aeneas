module
public import Aeneas.Std.Float.Lemmas.Core
public import Aeneas.Std.Float.Lemmas.Rust
public import Aeneas.Std.Float.Lemmas.Agree
@[expose] public section

/-!
# Lemma library A (DESIGN.md §9 M4)

- `Core`: fields, signs, classification, order keys, comparison and rounding facts about
  `IEEEFloat e m`, for every format;
- `Rust`: the algebra of `FScalar ty` (NaN, comparisons without trichotomy, signs, casts,
  float → integer);
- `Agree`: `≐` (agreement of results) and determinacy.
-/
