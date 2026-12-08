module
public import Aeneas
public import Aeneas.Std.Float.Libm.RustLibm.Boundary
public import Aeneas.Std.Float.Libm.RustLibm.Extracted.Types
@[expose] public section

/-!
# The external functions of the extracted `libm` crate

The crate's functions that Aeneas does not extract (`FunsExternal_Template.lean` of the
extraction: the modules that wrap the crate's generic layer, `extract/boundary.sh`) are the
boundary models (`Boundary.lean`), which always return.
-/

open Aeneas Aeneas.Std Result

namespace Aeneas.Std.RustLibm

/-- [libm::math::sqrt::sqrt] -/
def math.sqrt.sqrt (x : F64) : Result F64 := ok (Boundary.sqrt x)
/-- [libm::math::sqrt::sqrtf] -/
def math.sqrt.sqrtf (x : F32) : Result F32 := ok (Boundary.sqrtf x)
/-- [libm::math::fabs::fabs] -/
def math.fabs.fabs (x : F64) : Result F64 := ok (Boundary.fabs x)
/-- [libm::math::fabs::fabsf] -/
def math.fabs.fabsf (x : F32) : Result F32 := ok (Boundary.fabsf x)
/-- [libm::math::floor::floor] -/
def math.floor.floor (x : F64) : Result F64 := ok (Boundary.floor x)
/-- [libm::math::floor::floorf] -/
def math.floor.floorf (x : F32) : Result F32 := ok (Boundary.floorf x)
/-- [libm::math::scalbn::scalbn] -/
def math.scalbn.scalbn (x : F64) (n : I32) : Result F64 := ok (Boundary.scalbn x n)
/-- [libm::math::scalbn::scalbnf] -/
def math.scalbn.scalbnf (x : F32) (n : I32) : Result F32 := ok (Boundary.scalbnf x n)

end Aeneas.Std.RustLibm
