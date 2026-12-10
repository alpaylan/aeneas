module
public import Aeneas
public import CloneCount.CloneCount
public meta import CloneCount.CloneCount
public section

open Aeneas Aeneas.Std Result

/-! `vec![x; n]`, `Vec::resize` and `<[T]>::fill` clone `n - 1` times: with `Fussy`, whose `clone`
fails on 0, the models fail exactly where Rust panics (the `#[should_panic]` tests of
`tests/src/clone_count.rs`); the cases that need no clone are the `#[verify::test]`s. -/

namespace clone_count

theorem clone_zero_fails : Fussy.Insts.CoreCloneClone.clone 0#u8 = fail .assertionFailure := by
  simp [Fussy.Insts.CoreCloneClone.clone, massert]

theorem from_elem_two_fails : from_elem 0#u8 2#usize = fail .assertionFailure := by
  simp only [from_elem, alloc.vec.from_elem_global, alloc.vec.from_elem]
  rw [alloc.vec.extend_with_elems_clone_fail _ _ _ clone_zero_fails _ (by simp)]
  simp

theorem resize_by_two_fails :
    resize (alloc.vec.Vec.new Fussy) 2#usize 0#u8 = fail .assertionFailure := by
  simp only [resize, alloc.vec.Vec.resize]
  rw [ite_eq_right_of_eq_false _ _ (by simp),
    alloc.vec.extend_with_elems_clone_fail _ _ _ clone_zero_fails _ (by simp)]
  simp

/-- Does the computation fail (with any error)? -/
def fails {α : Type} (r : Result α) : Bool :=
  match r.match with
  | .vis _ _ => true
  | _ => false

/-- A vector of `len` copies of `Fussy(1)` (`len < 8`). -/
def ones (len : Nat) : alloc.vec.Vec Fussy :=
  alloc.vec.Vec.from (List.replicate (len % 8) 1#u8) (by simp; scalar_tac)

def usz (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩

/-! The failure sets on small lengths, the predicates of the native test `failure_sets`: a
`Fussy(0)` is cloned `n - 1` times by `vec![x; n]`, `new_len - len - 1` times by a growing
`resize` (never by a shrinking one) and `len - 1` times by `fill`. -/
#guard (List.range 2).all fun x => (List.range 9).all fun n =>
  fails (from_elem ⟨BitVec.ofNat _ x⟩ (usz n)) == (x == 0 && n ≥ 2)
#guard (List.range 2).all fun x => (List.range 6).all fun len => (List.range 9).all fun n =>
  fails (resize (ones len) (usz n) ⟨BitVec.ofNat _ x⟩) == (x == 0 && n ≥ len + 2)
#guard (List.range 2).all fun x => (List.range 6).all fun len =>
  fails (fill (ones len) ⟨BitVec.ofNat _ x⟩) == (x == 0 && len ≥ 2)

end clone_count
