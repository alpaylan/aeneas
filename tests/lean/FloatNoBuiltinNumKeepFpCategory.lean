import FloatNoBuiltinNumKeepFpCategory.Types
import FloatNoBuiltinNumKeepFpCategory.Funs
open Aeneas Aeneas.Std Result

/-!
`-no-builtin core::num::* -builtin core::num::FpCategory`
(`tests/src/float_no_builtin_num_keep_fp_category.rs`): `FpCategory` and `classify` keep their
models, which classify the NaN of an operation as `Nan` (`test_classify`).
-/

namespace float_no_builtin_num_keep_fp_category

/-- `classify` returns the model's `FpCategory`. -/
example : Std.F32 → Result Aeneas.Std.FpCategory := classify32

end float_no_builtin_num_keep_fp_category
