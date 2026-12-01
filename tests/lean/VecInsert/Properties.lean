module
public import Aeneas
public import VecInsert.VecInsert
public section

open Aeneas Aeneas.Std Result

/-! Proofs for `Vec::insert`: it can insert at the length, which appends. -/

namespace vec_insert

theorem insert_spec (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (x : Std.U32)
    (hbound : i.val ≤ v.length) (hsize : v.length < Usize.max) :
    insert v i x ⦃ nv => nv.val = v.val.insertIdx i x ⦄ := by
  unfold insert
  step*

theorem insert_at_len_spec (v : alloc.vec.Vec Std.U32) (x : Std.U32)
    (hsize : v.length < Usize.max) :
    insert_at_len v x ⦃ nv => nv.val = v.val ++ [x] ⦄ := by
  unfold insert_at_len
  step*
  simp_all [List.insertIdx_length_self]

/-- Rust panics if the index is greater than the length. -/
theorem insert_past_len_fails (x : Std.U32) :
    insert (alloc.vec.Vec.new Std.U32) 1#usize x = fail .arrayOutOfBounds := by
  simp [insert, alloc.vec.Vec.insert]

end vec_insert
