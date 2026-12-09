module
public import Aeneas.Std.Float.CR.Ival
public import Aeneas.Std.Float.IEEE.Round
@[expose] public section

/-!
# Rounding an enclosure: Ziv's strategy

A function value `v` is known only through enclosures `I prec ∋ v` that get narrower as the
working precision `prec` grows. It is rounded with the core's one rounding function:

- `locate p I` looks for a `Located` value (the core's input to `roundLocated`) that denotes
  *every* real in `I` with `p + 2` bits: the same integer part and the same `Loc` for both
  endpoints. Then `roundLocated` gives the correctly rounded value of `v`, whatever `v ∈ I` is
  (`CRSpec/Ziv.lean`).
- `ziv` tries `prec, 2·prec, 4·prec, …` under an explicit fuel.

Fuel exhaustion is an outcome, not a value: `Rounded.exhausted`. A transcendental function at a
nonzero dyadic argument is never a dyadic, so for the functions of `CR/` this only happens when
the enclosures are too wide for the fuel; the campaigns count it (`results/M5-*.md`).
-/

namespace Aeneas.Std.IEEE.CR

/-- The outcome of a reference computation. -/
inductive Rounded (α : Type) where
  /-- The value, rounded in the requested mode (`.rne`: the correctly rounded value). -/
  | ok (a : α)
  /-- The Ziv loop ran out of fuel before an enclosure decided the rounding. -/
  | exhausted
  /-- The reference has no implementation of this function. -/
  | unimplemented
deriving DecidableEq, Repr

namespace Rounded

def map {α β : Type} (f : α → β) : Rounded α → Rounded β
  | .ok a => .ok (f a)
  | .exhausted => .exhausted
  | .unimplemented => .unimplemented

/-- The value, or `d` when there is none. -/
def getD {α : Type} (r : Rounded α) (d : α) : α :=
  match r with
  | .ok a => a
  | _ => d

def isOk {α : Type} : Rounded α → Bool
  | .ok _ => true
  | _ => false

end Rounded

/-- A located value of sign `s` denoting every real of `[A · 2^ex, B · 2^ex]` (with `A > 0`),
with `p + 2` bits (`Located.Guarded p`), if both endpoints have the same integer part and the
same location in it. -/
def locateMag (p : Nat) (s : Bool) (A B : Nat) (ex : Int) : Option Located :=
  let k := fastLog2 A - (p + 1)
  let (nA, lA) := shiftLoc A k .exact
  let (nB, lB) := shiftLoc B k .exact
  if nA = nB ∧ lA = lB ∧ (A = B ∨ lA = .below ∨ lA = .above) then some ⟨s, nA, ex + k, lA⟩
  else none

/-- A located value denoting every real in `I`, if there is one (`I` must not contain zero). -/
def locate (p : Nat) (I : Ival) : Option Located :=
  if 0 < I.lo then locateMag p false I.lo.toNat I.hi.toNat I.ex
  else if I.hi < 0 then locateMag p true (-I.hi).toNat (-I.lo).toNat I.ex
  else none

/-- Ziv's loop: enclosures at `prec, 2·prec, …` until one is located, for at most `fuel`
tries. -/
def ziv (p : Nat) (enclose : Nat → Option Ival) : (fuel prec : Nat) → Option Located
  | 0, _ => none
  | fuel + 1, prec =>
    match (enclose prec).bind (locate p) with
    | some l => some l
    | none => ziv p enclose fuel (2 * prec)

/-- The number of Ziv tries: the last one works at `2^9 = 512` times the first precision. -/
def zivFuel : Nat := 10

/-- The first working precision for a format of precision `p`. -/
def zivPrec (p : Nat) : Nat := p + 24

/-- The correctly rounded (to nearest, ties to even) value of a real known by its enclosures. -/
def roundEnclosure {e m : Nat} (mode : Mode) (enclose : Nat → Option Ival) :
    Rounded (IEEEFloat e m) :=
  match ziv (m + 1) enclose zivFuel (zivPrec (m + 1)) with
  | some l => .ok (IEEEFloat.roundLocated mode l)
  | none => .exhausted

end Aeneas.Std.IEEE.CR
