module
public import Aeneas
public import AssertKinds.AssertKinds
public meta import AssertKinds.AssertKinds
public section

open Aeneas Aeneas.Std Result

/-! Each Rust built-in check fails with its error: the tables of the native test `kinds`
(`tests/src/assert_kinds.rs`), checked here on the same inputs (every `u8`/`i8`, and indices up
to 7). A bounds check is `arrayOutOfBounds`, an overflow check `integerOverflow`, a division or
remainder by zero `divisionByZero`, an `assert!` `assertionFailure`. -/

namespace assert_kinds

/-- The error of a failure, `none` if the computation succeeds. -/
def error? {α : Type} (r : Result α) : Option Error :=
  match r.match with
  | .vis (.fail e) _ => some e
  | _ => none

def u8 (n : Nat) : Std.U8 := ⟨BitVec.ofNat _ n⟩
def i8 (n : Int) : Std.I8 := ⟨BitVec.ofInt _ n⟩
def usz (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩
def u32 (n : Nat) : Std.U32 := ⟨BitVec.ofNat _ n⟩

def bounds (i len : Nat) : Option Error := if i ≥ len then some .arrayOutOfBounds else none
def overflow (v lo hi : Int) : Option Error :=
  if v < lo ∨ v > hi then some .integerOverflow else none

def a : Std.Array Std.U8 4#usize := Std.Array.make 4#usize [1#u8, 2#u8, 3#u8, 4#u8]
def s3 : Slice Std.U8 := Slice.from [1#u8, 2#u8, 3#u8] (by simp; scalar_tac)
def z3 : Slice Std.U8 := Slice.from [0#u8, 0#u8, 0#u8] (by simp; scalar_tac)
def vu8 : alloc.vec.Vec Std.U8 := alloc.vec.Vec.from [0#u8] (by scalar_tac)
def vi8 : alloc.vec.Vec Std.I8 := alloc.vec.Vec.from [0#i8] (by scalar_tac)

/-! `arr_write_generic` (through `arr_write4`) and `vec_store_div`/`vec_store_rem` translate a
check that stays an assert in the LLBC (`massert_with`); the other functions check inside the
operation (`Array.index_usize`, `x + y`, ...). -/

#guard (List.range 8).all fun i =>
  error? (arr_read a (usz i)) == bounds i 4 &&
  error? (arr_write a (usz i) 9#u8) == bounds i 4 &&
  error? (arr_write4 a (usz i) 9#u8) == bounds i 4 &&
  error? (slice_read s3 (usz i)) == bounds i 3 &&
  error? (slice_write z3 (usz i) 9#u8) == bounds i 3 &&
  (List.range 256).all fun x =>
    error? (arr_add_assign a (usz i) (u8 x)) ==
      (bounds i 4).or (overflow ((i % 4 : Nat) + 1 + x) 0 255)

#guard (List.range 256).all fun x => (List.range 256).all fun y =>
  error? (add (u8 x) (u8 y)) == overflow (x + y) 0 255 &&
  error? (sub (u8 x) (u8 y)) == overflow (x - y : Int) 0 255 &&
  error? (mul (u8 x) (u8 y)) == overflow (x * y) 0 255 &&
  error? (vec_store_add vu8 (u8 x) (u8 y)) == overflow (x + y) 0 255

#guard (List.range 256).all fun x' => let x : Int := x' - 128
  error? (neg (i8 x)) == overflow (-x) (-128) 127 &&
  (List.range 256).all fun y' => let y : Int := y' - 128
    let k := if y = 0 then some .divisionByZero else overflow (x.tdiv y) (-128) 127
    error? (div (i8 x) (i8 y)) == k && error? (rem (i8 x) (i8 y)) == k &&
    error? (vec_store_div vi8 (i8 x) (i8 y)) == k && error? (vec_store_rem vi8 (i8 x) (i8 y)) == k

#guard (List.range 256).all fun x => (List.range 40).all fun y =>
  let k := if y ≥ 8 then some .integerOverflow else none
  error? (shl (u8 x) (u32 y)) == k && error? (shr (i8 x) (u32 y)) == k &&
  error? (vec_store_shl vu8 (u8 x) (u32 y)) == k

#guard (List.range 256).all fun x =>
  error? (user_assert (u8 x)) == if x = 0 then some .assertionFailure else none

end assert_kinds
