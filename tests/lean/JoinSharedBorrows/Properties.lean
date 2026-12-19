module
public import Aeneas
public import JoinSharedBorrows.JoinSharedBorrows
public meta import JoinSharedBorrows.JoinSharedBorrows
public section

open Aeneas Aeneas.Std Result

/-! The functions of `tests/src/join_shared_borrows.rs` on small domains, exhaustively, against
closed forms: the native test `exhaustive` checks the same closed forms on the Rust functions. -/

namespace join_shared_borrows


/-- The words over `alphabet` of length at most `len`. -/
def words (alphabet : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | len + 1 => [] :: (words alphabet len).flatMap fun w => alphabet.map fun c => c :: w

/-- The word `w`, of length at most 4, as a slice of bytes. -/
def bytes (w : List Nat) : Slice Std.U8 :=
  Slice.from ((w.take 4).map fun c => ⟨BitVec.ofNat _ c⟩) (by simp; scalar_tac)

/-- The value of a decimal number with an optional sign (`-` only if `signed`), if it is in the
range of `i8`: the closed form `decimal` of the native test (`+` is 43, `-` is 45, `0` is 48). -/
def decimal (s : List Nat) (signed : Bool) : Option Int :=
  let (negative, digits) : Bool × List Nat :=
    match s with
    | 43 :: ds => (false, ds)
    | 45 :: ds => if signed then (true, ds) else (false, s)
    | _ => (false, s)
  if digits.isEmpty || !(digits.all fun c => 48 ≤ c && c ≤ 57) then none
  else
    let v : Int := digits.foldl (fun acc c => acc * 10 + ((c : Int) - 48)) 0
    let v := if negative then -v else v
    if -128 ≤ v && v ≤ 127 then some v else none

/-! `parse_i8` is `decimal`, on the words of length at most 4 over `+-01278a` -/
#guard (words [43, 45, 48, 49, 50, 55, 56, 97] 4).all fun w => [false, true].all fun signed =>
  (parse_i8 (bytes w) signed).reducesTo ((decimal w signed).map fun v => ⟨BitVec.ofInt _ v⟩)

def u32 (n : Nat) : Std.U32 := ⟨BitVec.ofNat _ n⟩

/-! `sum_first_or_src` adds the first value then `n - 1` times `src` -/
#guard [none, some 0, some 1, some 5].all fun o => (List.range 4).all fun src =>
  (List.range 4).all fun n =>
    (sum_first_or_src (o.map u32) (u32 src) (u32 n)).reducesTo
      (u32 (if n = 0 then 0 else o.getD src + (n - 1) * src))

def i32 (v : Int) : Std.I32 := ⟨BitVec.ofInt _ v⟩

/-- The bounds with the values `-4, -2, 0, 2, 4`. -/
def bnds : List (Bnd Int) :=
  .Unbounded :: [-4, -2, 0, 2, 4].flatMap fun v => [.Included v, .Excluded v]

def Bnd.toI32 : Bnd Int → Bnd Std.I32
  | .Included v => .Included (i32 v)
  | .Excluded v => .Excluded (i32 v)
  | .Unbounded => .Unbounded

/-- Whether `item` is within the bounds: the closed form `within` of the native test. -/
def within (start «end» : Bnd Int) (item : Int) : Bool :=
  let afterStart := match start with
    | .Included s => s ≤ item
    | .Excluded s => s < item
    | .Unbounded => true
  let beforeEnd := match «end» with
    | .Included e => item ≤ e
    | .Excluded e => item < e
    | .Unbounded => true
  afterStart && beforeEnd

/-- The items `-5, ..., 5`. -/
def items : List Int := (List.range 11).map fun i => (i : Int) - 5

/-! `bounds_contain` holds for the items within the bounds -/
#guard bnds.all fun start => bnds.all fun «end» => items.all fun item =>
  (bounds_contain start.toI32 «end».toI32 (i32 item)).reducesTo (within start «end» item)

/-! A range contains the items within its bounds, and is empty if it contains no item: its bounds
are even, and the items in `-5, ..., 5` include the odd numbers between them -/
#guard bnds.all fun start => bnds.all fun «end» =>
  let r : Range := { start := start.toI32, «end» := «end».toI32 }
  (items.all fun item => (range_contains r (i32 item)).reducesTo (within start «end» item)) &&
  (range_is_empty r).reducesTo (!items.any fun item => within start «end» item)

end join_shared_borrows
