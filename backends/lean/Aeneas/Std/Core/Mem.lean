/- `core::mem` -/
module
public import Aeneas.Std.Core.Marker
public import Aeneas.Std.WP
public import Aeneas.Tactic.Step.Init
public section

namespace Aeneas.Std

open Result WP

/-!
# `size_of`

The size of a type comes from its instance of `core.marker.Sized`: see the comments there.
-/

/-- Model of the compiler intrinsic behind `size_of`
(<https://doc.rust-lang.org/std/intrinsics/fn.size_of.html>). -/
@[expose, rust_fun "core::intrinsics::size_of"]
def core.intrinsics.size_of {T : Type _} (SizedInst : core.marker.Sized T) : Result Usize :=
  ok SizedInst.SIZE

/-- Model of `size_of` (<https://doc.rust-lang.org/std/mem/fn.size_of.html>). -/
@[expose, rust_fun "core::mem::size_of"]
def core.mem.size_of {T : Type _} (SizedInst : core.marker.Sized T) : Result Usize :=
  ok SizedInst.SIZE

@[step]
theorem core.intrinsics.size_of.spec {T : Type _} (SizedInst : core.marker.Sized T) :
    core.intrinsics.size_of SizedInst ⦃ s => s = SizedInst.SIZE ⦄ := by
  simp [core.intrinsics.size_of]

@[step]
theorem core.mem.size_of.spec {T : Type _} (SizedInst : core.marker.Sized T) :
    core.mem.size_of SizedInst ⦃ s => s = SizedInst.SIZE ⦄ := by
  simp [core.mem.size_of]

end Aeneas.Std
