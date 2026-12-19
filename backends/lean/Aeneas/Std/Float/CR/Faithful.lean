module
public import Aeneas.Std.Float.CR.Instance
@[expose] public section

/-!
# The faithful set of a libm call (DESIGN.md §5.2, robust witnesses)

A faithful libm returns, for each call, the rounding of the exact value down or up: at most two
values. `faithful1 f x` computes that set for a reference function `f` (in every rounding mode,
`CR/Funcs.lean`) as the list `[RD, RU]` of Rust values, and `Rounded.all` checks a Boolean
property on every member. A property that holds on every member of the set holds for every
faithful libm (`CRSpec/Faithful.lean`); for several calls the checks nest, which is the finite
case split of DESIGN.md §5.2, decided by the kernel at each leaf.

When the reference does not decide a rounding (`exhausted`), the set is not known and
`Rounded.all` is `false`: the check fails, it never passes vacuously.
-/

namespace Aeneas.Std.LibmCR

open IEEE

variable {ty : FScalarTy}

/-- A reference function, in every rounding mode, on the bits of a format. -/
abbrev Ref1 (ty : FScalarTy) :=
  Mode → IEEEFloat ty.e ty.m → CR.Rounded (IEEEFloat ty.e ty.m)

abbrev Ref2 (ty : FScalarTy) :=
  Mode → IEEEFloat ty.e ty.m → IEEEFloat ty.e ty.m → CR.Rounded (IEEEFloat ty.e ty.m)

/-- The rounding down and the rounding up, as Rust values. -/
def faithfulOf (lo hi : CR.Rounded (IEEEFloat ty.e ty.m)) : CR.Rounded (List (FScalar ty)) :=
  match lo, hi with
  | .ok a, .ok b => .ok [FScalar.ofCore a, FScalar.ofCore b]
  | .unimplemented, _ | _, .unimplemented => .unimplemented
  | _, _ => .exhausted

/-- The faithful set of `f` at `x`. -/
def faithful1 (f : Ref1 ty) (x : FScalar ty) : CR.Rounded (List (FScalar ty)) :=
  faithfulOf (f .rdn x.toCore) (f .rup x.toCore)

/-- The faithful set of `f` at `(x, y)`. -/
def faithful2 (f : Ref2 ty) (x y : FScalar ty) : CR.Rounded (List (FScalar ty)) :=
  faithfulOf (f .rdn x.toCore y.toCore) (f .rup x.toCore y.toCore)

end Aeneas.Std.LibmCR

namespace Aeneas.Std.IEEE.CR.Rounded

/-- `p` holds on every member of a decided set; `false` when the set is not decided. -/
def all {α : Type} (r : Rounded (List α)) (p : α → Bool) : Bool :=
  match r with
  | .ok l => l.all p
  | _ => false

end Aeneas.Std.IEEE.CR.Rounded
