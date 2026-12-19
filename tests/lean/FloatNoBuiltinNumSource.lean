import FloatNoBuiltinNumSource.Types
import FloatNoBuiltinNumSource.Funs
open Aeneas Aeneas.Std Result

/-!
`core::num::FpCategory`, `f32::classify` and `f64::classify` translated from their source under
`-no-builtin core::num::*` (`tests/src/float_no_builtin_num_source.rs`).
-/

namespace float_no_builtin_num_source

/-- `classify` returns the crate's translation of `FpCategory`, not the model's. -/
example : Std.F32 → Result core.num.FpCategory := classify32

/-- The error of a failure, `none` if the computation succeeds. -/
def error? {α : Type} (r : Result α) : Option Error :=
  match r.match with
  | .vis (.fail e) _ => some e
  | _ => none

/-! The source of `classify` reads `to_bits`, and Rust does not specify the bits of the NaN of an
operation or of a constant evaluation: the model of `to_bits` fails with `nondeterministic` on
it, and so does `classify`, where Rust answers `Nan` (the model of `classify` does:
`FloatNoBuiltinNumKeepFpCategory`). A NaN that `from_bits` builds has known bits, and is
classified exactly (`test_classify`). -/

-- The NaN of a constant evaluation (`const { 0.0f32 / 0.0 }`)
#guard error? (classify32 (FScalar.lit .F32 0x7fc00000)) == some .nondeterministic
#guard error? (classify64 (FScalar.lit .F64 0x7ff8000000000000)) == some .nondeterministic
-- The NaN of an operation
#guard error? (classify_quotient32 (FScalar.lit .F32 0) (FScalar.lit .F32 0)) ==
  some .nondeterministic
#guard error? (classify_quotient64 (FScalar.lit .F64 0) (FScalar.lit .F64 0)) ==
  some .nondeterministic
-- A NaN with known bits
#guard error? (classify32 (FScalar.ofBits .F32 0x7fc00000)) == none

end float_no_builtin_num_source
