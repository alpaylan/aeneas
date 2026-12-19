module
public import Aeneas.Std.Float.IEEE.Decode
public import Aeneas.Std.Float.IEEE.Exact
@[expose] public section

/-!
# Arithmetic operations

Each operation is `round mode` applied to the exact result of the operands' exact values.
This file contains no rounding logic and no special cases of its own.
-/

namespace Aeneas.Std.IEEE.IEEEFloat

variable {e m : Nat}

def add (mode : Mode) (x y : IEEEFloat e m) : IEEEFloat e m :=
  round mode (Ext.add mode x.decode y.decode)

def sub (mode : Mode) (x y : IEEEFloat e m) : IEEEFloat e m :=
  round mode (Ext.add mode x.decode (Ext.neg y.decode))

def mul (mode : Mode) (x y : IEEEFloat e m) : IEEEFloat e m :=
  round mode (Ext.mul x.decode y.decode)

def div (mode : Mode) (x y : IEEEFloat e m) : IEEEFloat e m :=
  round mode (Ext.div (m + 1) x.decode y.decode)

def fma (mode : Mode) (x y z : IEEEFloat e m) : IEEEFloat e m :=
  round mode (Ext.fma mode x.decode y.decode z.decode)

def sqrt (mode : Mode) (x : IEEEFloat e m) : IEEEFloat e m :=
  round mode (Ext.sqrt (m + 1) x.decode)

/-- The C `fmod` remainder (Rust's `%`). It is exact, so it takes no rounding mode. -/
def fmod (x y : IEEEFloat e m) : IEEEFloat e m :=
  round .rne (Ext.fmod x.decode y.decode)

end Aeneas.Std.IEEE.IEEEFloat
