module
public import Aeneas.Std.Core.Core
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Notations
public section

namespace Aeneas.Std

@[rust_trait "core::marker::StructuralPartialEq"]
structure core.marker.StructuralPartialEq (Self : Type _) where

@[rust_trait "core::marker::Freeze"]
structure core.marker.Freeze (Self : Type _) where

/-!
# Sized
-/

/-- Model of `Sized` (<https://doc.rust-lang.org/std/marker/trait.Sized.html>): the types whose
size is known at compile time. An instance is the size of a Rust type, in bytes.

**The size is not a function of the Lean type**: `u8`, `&u8` and `Box<u8>` have different sizes and
are all translated to `U8`. This is why there is no `Sized` instance to infer from a Lean type: like
for the other traits, Aeneas chooses the instance from the Rust type, and the functions which are
generic in `T` and need the size of `T` take it as an argument.

There are instances for the types whose size the Rust language fixes
(<https://doc.rust-lang.org/reference/type-layout.html#primitive-data-layout>). -/
@[rust_trait "core::marker::Sized" (consts := ["SIZE"])]
structure core.marker.Sized (Self : Type _) where
  /-- The size, in bytes. -/
  SIZE : Usize

@[expose, reducible, rust_trait_impl "core::marker::Sized<()>"]
def core.marker.SizedUnit : core.marker.Sized Unit := { SIZE := 0#usize }

@[expose, reducible, rust_trait_impl "core::marker::Sized<bool>"]
def core.marker.SizedBool : core.marker.Sized Bool := { SIZE := 1#usize }

@[expose, reducible, rust_trait_impl "core::marker::Sized<char>"]
def core.marker.SizedChar : core.marker.Sized Char := { SIZE := 4#usize }

@[expose, reducible, rust_trait_impl "core::marker::Sized<u8>"]
def core.marker.SizedU8 : core.marker.Sized U8 := { SIZE := 1#usize }

@[expose, reducible, rust_trait_impl "core::marker::Sized<u16>"]
def core.marker.SizedU16 : core.marker.Sized U16 := { SIZE := 2#usize }

@[expose, reducible, rust_trait_impl "core::marker::Sized<u32>"]
def core.marker.SizedU32 : core.marker.Sized U32 := { SIZE := 4#usize }

@[expose, reducible, rust_trait_impl "core::marker::Sized<u64>"]
def core.marker.SizedU64 : core.marker.Sized U64 := { SIZE := 8#usize }

@[expose, reducible, rust_trait_impl "core::marker::Sized<u128>"]
def core.marker.SizedU128 : core.marker.Sized U128 := { SIZE := 16#usize }

@[expose, reducible, rust_trait_impl "core::marker::Sized<i8>"]
def core.marker.SizedI8 : core.marker.Sized I8 := { SIZE := 1#usize }

@[expose, reducible, rust_trait_impl "core::marker::Sized<i16>"]
def core.marker.SizedI16 : core.marker.Sized I16 := { SIZE := 2#usize }

@[expose, reducible, rust_trait_impl "core::marker::Sized<i32>"]
def core.marker.SizedI32 : core.marker.Sized I32 := { SIZE := 4#usize }

@[expose, reducible, rust_trait_impl "core::marker::Sized<i64>"]
def core.marker.SizedI64 : core.marker.Sized I64 := { SIZE := 8#usize }

@[expose, reducible, rust_trait_impl "core::marker::Sized<i128>"]
def core.marker.SizedI128 : core.marker.Sized I128 := { SIZE := 16#usize }

/-- The size of a pointer of the platform, in bytes: 8 on the 64-bit platforms. -/
@[expose, reducible]
def core.marker.pointerSize : Usize :=
  UScalar.ofNat (System.Platform.numBits / 8)
    (by grind [UScalar.cMax, UScalar.rMax, U32.rMax, System.Platform.numBits])

@[simp, scalar_tac_simps]
theorem core.marker.pointerSize_val :
    core.marker.pointerSize.val = System.Platform.numBits / 8 := by
  simp [core.marker.pointerSize]

@[expose, reducible, rust_trait_impl "core::marker::Sized<usize>"]
def core.marker.SizedUsize : core.marker.Sized Usize := { SIZE := core.marker.pointerSize }

@[expose, reducible, rust_trait_impl "core::marker::Sized<isize>"]
def core.marker.SizedIsize : core.marker.Sized Isize := { SIZE := core.marker.pointerSize }

end Aeneas.Std
