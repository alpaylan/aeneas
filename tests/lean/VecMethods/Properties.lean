module
public import Aeneas
public import VecMethods.VecMethods
public section

open Aeneas Aeneas.Std Result

/-! Proofs for the `Vec::is_empty`, `Vec::as_slice` and `Vec::as_mut_slice` examples. -/

namespace vec_methods

/-- A new vector is empty… -/
theorem new_is_empty_spec : new_is_empty ⦃ b => b = true ⦄ := by
  unfold new_is_empty
  step*

/-- …and is not empty after a `push`. -/
theorem pushed_is_empty_spec : pushed_is_empty ⦃ b => b = false ⦄ := by
  unfold pushed_is_empty
  step*

/-- `is_empty` guarding an index: its spec gives the bound needed to index the vector. -/
theorem first_or_spec (v : alloc.vec.Vec Std.U32) (d : Std.U32) :
    first_or v d ⦃ x => x = if v.length = 0 then d else v.val[0]! ⦄ := by
  unfold first_or
  step*
  grind

/-- `as_slice` has the length of the vector… -/
theorem as_slice_len_spec (v : alloc.vec.Vec Std.U32) :
    as_slice_len v ⦃ n => n.val = v.length ⦄ := by
  unfold as_slice_len
  step*

/-- …and its elements. -/
theorem as_slice_first_spec (v : alloc.vec.Vec Std.U32) (h : 0 < v.length) :
    as_slice_first v ⦃ x => x = v.val[0]! ⦄ := by
  unfold as_slice_first
  step*
  simp_all

/-- A write through `as_mut_slice` updates the vector. -/
theorem as_mut_slice_set_first_spec (v : alloc.vec.Vec Std.U32) (x : Std.U32)
    (h : 0 < v.length) :
    as_mut_slice_set_first v x ⦃ v' => v'.val = v.val.set 0 x ⦄ := by
  unfold as_mut_slice_set_first
  step*
  simp_all

end vec_methods
