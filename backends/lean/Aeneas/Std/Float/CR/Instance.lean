module
public import Aeneas.Std.Float.CR.Funcs
public import Aeneas.Std.Float.Rust.Libm
@[expose] public section

/-!
# `Libm.correctlyRounded`: the reference libm (DESIGN.md §5.2, instance 1)

`LibmCR.f` is the reference function `f` on Rust values: the core function of `CR/Funcs.lean`
on the bits `toCore` reads, with a NaN result as the arithmetic `nan` (like every other Rust
float operation, `FScalar.arith1`). Its outcome is explicit: `ok`, `exhausted` or
`unimplemented`.

`Libm.correctlyRounded` is the `Libm` whose fields are the `ok` values. The class needs total
functions, so where there is no `ok` value a field returns `nan`. That value carries no claim:
every correctness theorem about the instance (`CRSpec/`) assumes the outcome is `ok`, which the
kernel decides for each concrete call (`LibmCR.Decided`). The campaigns of `results/M5-*.md`
count `exhausted` outcomes over all inputs tested.

It is not a global instance: claims quantify over every `Libm`, and witnesses name this one.
-/

namespace Aeneas.Std

open IEEE

namespace LibmCR

variable {ty : FScalarTy}

/-- A reference function on Rust values. -/
def lift1 (f : IEEEFloat ty.e ty.m → CR.Rounded (IEEEFloat ty.e ty.m)) (x : FScalar ty) :
    CR.Rounded (FScalar ty) :=
  (f x.toCore).map FScalar.ofCore

def lift2 (f : IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m → CR.Rounded (IEEEFloat ty.e ty.m))
    (x y : FScalar ty) : CR.Rounded (FScalar ty) :=
  (f x.toCore y.toCore).map FScalar.ofCore

def sin : FScalar ty → CR.Rounded (FScalar ty) := lift1 (CR.sin .rne)
def cos : FScalar ty → CR.Rounded (FScalar ty) := lift1 (CR.cos .rne)
def atan : FScalar ty → CR.Rounded (FScalar ty) := lift1 (CR.atan .rne)
def tan : FScalar ty → CR.Rounded (FScalar ty) := lift1 (CR.tan .rne)
def atan2 : FScalar ty → FScalar ty → CR.Rounded (FScalar ty) := lift2 (CR.atan2 .rne)
def hypot : FScalar ty → FScalar ty → CR.Rounded (FScalar ty) := lift2 (CR.hypot .rne)

/-- A function the reference does not implement. -/
def none1 (_ : FScalar ty) : CR.Rounded (FScalar ty) := .unimplemented
def none2 (_ _ : FScalar ty) : CR.Rounded (FScalar ty) := .unimplemented

end LibmCR

/-- The correctly rounded reference libm. Fields without an `ok` outcome return `nan`, about
which nothing is claimed (module doc). Not a global instance (claims quantify over every
`Libm`). -/
@[instance_reducible]
def Libm.correctlyRounded : Libm where
  powi _ _ := .nan
  powf x y := (LibmCR.none2 x y).getD .nan
  exp x := (LibmCR.none1 x).getD .nan
  exp2 x := (LibmCR.none1 x).getD .nan
  log x := (LibmCR.none1 x).getD .nan
  log2 x := (LibmCR.none1 x).getD .nan
  log10 x := (LibmCR.none1 x).getD .nan
  sin x := (LibmCR.sin x).getD .nan
  cos x := (LibmCR.cos x).getD .nan
  tan x := (LibmCR.tan x).getD .nan
  asin x := (LibmCR.none1 x).getD .nan
  acos x := (LibmCR.none1 x).getD .nan
  atan x := (LibmCR.atan x).getD .nan
  atan2 y x := (LibmCR.atan2 y x).getD .nan
  expm1 x := (LibmCR.none1 x).getD .nan
  log1p x := (LibmCR.none1 x).getD .nan
  sinh x := (LibmCR.none1 x).getD .nan
  cosh x := (LibmCR.none1 x).getD .nan
  tanh x := (LibmCR.none1 x).getD .nan
  asinh x := (LibmCR.none1 x).getD .nan
  acosh x := (LibmCR.none1 x).getD .nan
  hypot x y := (LibmCR.hypot x y).getD .nan
  cbrt x := (LibmCR.none1 x).getD .nan
  fdim x y := (LibmCR.none2 x y).getD .nan
  tgamma x := (LibmCR.none1 x).getD .nan
  lgammaR _ := (.nan, 0)
  erf x := (LibmCR.none1 x).getD .nan
  erfc x := (LibmCR.none1 x).getD .nan

end Aeneas.Std
