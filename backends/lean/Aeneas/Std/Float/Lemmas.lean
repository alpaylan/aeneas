module
public import Aeneas.Std.Float.Lemmas.Fields
public import Aeneas.Std.Float.Lemmas.Compare
public import Aeneas.Std.Float.Lemmas.Sign
public import Aeneas.Std.Float.Lemmas.Cmp
public import Aeneas.Std.Float.Lemmas.Casts
public import Aeneas.Std.Float.Lemmas.Outcome

/-!
# Lemma library A: decode-level algebra of the float layer (DESIGN.md §9 M4)

General statements about the IEEE core and the Rust float layer that need no real numbers
(those are in `Float/Spec/*`):
- `Fields`: a pattern is its sign, exponent and fraction fields; `neg`, `abs`, `copySign` change
  only the sign; classification is invariant under them.
- `Compare`: the IEEE comparison, its `none` case (NaN), swap, reflexivity on non-NaN values,
  IEEE equality as representation equality up to the sign of zero, negation.
- `Sign`: NaN-ness of the Rust values, the NaN rule of arithmetic, the sign algebra on `FScalar`.
- `Cmp`: the order laws of Rust's comparisons without trichotomy, and `x >= 0 → x.abs() == x`.
- `Casts`: saturation, NaN to zero, and agreement of the saturating and unchecked casts.
- `Outcome`: the exact domains of the class D/E/G operations, and their predicted values.
-/
