module
public import Aeneas
public import NonzeroNiche.NonzeroNiche
public meta import NonzeroNiche.NonzeroNiche
public section

open Aeneas Aeneas.Std Result

/-! `NonZero::<T>::new n` is `None` if `n = 0` and `Some n` otherwise, and `get` returns the
value: the table of the native test `new_and_get` (`tests/src/nonzero_niche.rs`), checked on the
translation on the same inputs (every `u8` and `i8`; for the other types, the bounds, their
neighbours, `-1` (wrapping), `0`, `1` and `2`). -/

namespace nonzero_niche

/-- `new x` is `None` exactly on `0`, `get (new x)` is `x`. -/
def niche {T : Type} [BEq T] (zero : T) (new : T → Result (Option T)) (roundtrip : T → Result T)
    (get : T → Result T) (x : T) : Bool :=
  (new x).reducesTo (if x == zero then none else some x) && (roundtrip x).reducesTo x &&
  (x == zero || (get x).reducesTo x)

/-- The inputs of the native test, for a type of `bits` bits. -/
def bounds (signed : Bool) (bits : Nat) : List Int :=
  let min : Int := if signed then -2 ^ (bits - 1) else 0
  let max : Int := if signed then 2 ^ (bits - 1) - 1 else 2 ^ bits - 1
  [min, min + 1, 0, 1, max - 1, max, -1, 2]

#guard (List.range 256).all fun n =>
  niche 0#u8 new_u8 roundtrip_u8 get_u8 ⟨BitVec.ofNat _ n⟩ &&
  niche 0#i8 new_i8 roundtrip_i8 get_i8 ⟨BitVec.ofInt _ (n - 128 : Int)⟩

#guard (bounds false 16).all fun v => niche 0#u16 new_u16 roundtrip_u16 get_u16 ⟨BitVec.ofInt _ v⟩
#guard (bounds false 32).all fun v => niche 0#u32 new_u32 roundtrip_u32 get_u32 ⟨BitVec.ofInt _ v⟩
#guard (bounds false 64).all fun v => niche 0#u64 new_u64 roundtrip_u64 get_u64 ⟨BitVec.ofInt _ v⟩
#guard (bounds false 128).all fun v =>
  niche 0#u128 new_u128 roundtrip_u128 get_u128 ⟨BitVec.ofInt _ v⟩
#guard (bounds false System.Platform.numBits).all fun v =>
  niche 0#usize new_usize roundtrip_usize get_usize ⟨BitVec.ofInt _ v⟩
#guard (bounds true 16).all fun v => niche 0#i16 new_i16 roundtrip_i16 get_i16 ⟨BitVec.ofInt _ v⟩
#guard (bounds true 32).all fun v => niche 0#i32 new_i32 roundtrip_i32 get_i32 ⟨BitVec.ofInt _ v⟩
#guard (bounds true 64).all fun v => niche 0#i64 new_i64 roundtrip_i64 get_i64 ⟨BitVec.ofInt _ v⟩
#guard (bounds true 128).all fun v =>
  niche 0#i128 new_i128 roundtrip_i128 get_i128 ⟨BitVec.ofInt _ v⟩
#guard (bounds true System.Platform.numBits).all fun v =>
  niche 0#isize new_isize roundtrip_isize get_isize ⟨BitVec.ofInt _ v⟩

end nonzero_niche
