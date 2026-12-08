module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Float.Rust
@[expose] public section

/-!
# The model boundary of the extracted `libm` crate

`libm` 0.2.16 implements the operations IEEE 754 specifies exactly (rounding to an integral
value, `scaleB`, `abs`, square root, …) once, generically over its `Float` trait
(`src/math/generic/*.rs`), and its concrete functions (`floor`, `scalbn`, `sqrtf`, …) are thin
wrappers over these generic ones. Aeneas cannot translate that trait: its integer traits have
recursive associated types (`MinInt::OtherSign: MinInt`), which Charon cannot lift to type
parameters, and Aeneas does not support the trait type constraints that remain (ROADMAP row
"libm generic layer"). So the boundary of the extraction is drawn, mechanically, at the modules
of `src/math` that call into `math::generic` (`aeneas-floats/libm/extract/boundary.sh`): Charon
keeps them opaque, and the functions below model the ones the extracted code reaches.

Each model is the IEEE operation the libm function implements, from the IEEE core and the Rust
float layer, so it is trusted by testing exactly as those are, and additionally tested bitwise
against the crate's own implementation (`aeneas-floats/libm/`, results/LIBM-SUMMARY.md). On a
NaN *input* the libm functions return the input's bits or an arithmetic NaN; the models return
`nan` (an arithmetic NaN with unknown bits), the sound imprecision of DESIGN.md §4.2.
-/

namespace Aeneas.Std

namespace IEEE.Ext

/-- `x · 2^n`, exactly. -/
def scaleB (n : Int) : Ext → Ext
  | .num x => .num { x with ex := x.ex + n }
  | x => x

end IEEE.Ext

namespace IEEE.IEEEFloat

variable {e m : Nat}

/-- IEEE 754 `scaleB(x, n)` (§5.3.3): `x · 2^n`, rounded once. -/
def scaleB (mode : Mode) (x : IEEEFloat e m) (n : Int) : IEEEFloat e m :=
  round mode (Ext.scaleB n x.decode)

end IEEE.IEEEFloat

namespace FScalar

variable {ty : FScalarTy}

/-- libm `scalbn(x, n)` (`generic/scalbn.rs`): `x · 2^n` rounded to nearest, ties to even. The
crate prescales by `2^±(emax)` (and by `2^(emin+p)` below the normal range) before one final
multiplication; each prescaling step is exact or ends in the same overflow or zero as the
exact product, so the result is IEEE `scaleB`. -/
def scalbn (x : FScalar ty) (n : Int) : FScalar ty :=
  arith1 (IEEE.IEEEFloat.scaleB .rne · n) x

/-- libm `fdim(x, y)` (`generic/fdim.rs`): "`if x <= y { F::ZERO } else { x - y }`". -/
def fdim (x y : FScalar ty) : FScalar ty :=
  if le x y then .bits (IEEE.IEEEFloat.zero false) else sub x y

end FScalar

/-! ## The opaque libm functions the extraction reaches

One model per libm function, named after it. `floor` and `sqrt` are IEEE roundToIntegral
(towards −∞) and squareRoot (`generic/floor.rs`, `generic/sqrt.rs`, both exact or correctly
rounded); `fabs` is the bitwise absolute value (`generic/fabs.rs`: "`x.to_bits() & abs_mask`"). -/

namespace RustLibm.Boundary

def fabsf (x : F32) : F32 := FScalar.fabs x
def fabs (x : F64) : F64 := FScalar.fabs x
def floorf (x : F32) : F32 := FScalar.floor x
def floor (x : F64) : F64 := FScalar.floor x
def sqrtf (x : F32) : F32 := FScalar.sqrt x
def sqrt (x : F64) : F64 := FScalar.sqrt x
def scalbnf (x : F32) (n : I32) : F32 := FScalar.scalbn x n.val
def scalbn (x : F64) (n : I32) : F64 := FScalar.scalbn x n.val
def fdimf (x y : F32) : F32 := FScalar.fdim x y
def fdim (x y : F64) : F64 := FScalar.fdim x y

end RustLibm.Boundary
end Aeneas.Std
