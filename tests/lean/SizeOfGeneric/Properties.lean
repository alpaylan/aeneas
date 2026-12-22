module
public import Aeneas
public import SizeOfGeneric.SizeOfGeneric
public section

open Aeneas Aeneas.Std Result

/-! Proofs about code which is generic in the size of its type parameters: `step` uses the
specification of `size_of`, whose result is the size given by the `Sized` instance. -/

namespace size_of_generic

variable {T U : Type} (instT : core.marker.Sized T) (instU : core.marker.Sized U)

@[step]
theorem size_spec : size instT ⦃ s => s = instT.SIZE ⦄ := by
  unfold size
  step*

@[step]
theorem intrinsic_size_spec : intrinsic_size instT ⦃ s => s = instT.SIZE ⦄ := by
  unfold intrinsic_size
  step*

@[step]
theorem second_spec (x : T) : second instU x ⦃ s => s = instU.SIZE ⦄ := by
  unfold second
  step*

/-- The sizes of `T` and `U` are not mixed up. -/
theorem swapped_spec (x : T) (y : U)
    (h : instU.SIZE.val * 100 + instT.SIZE.val ≤ Usize.max) :
    swapped instT instU x y ⦃ s => s.val = instU.SIZE.val * 100 + instT.SIZE.val ⦄ := by
  unfold swapped
  step*

theorem can_not_overflow_spec (radix : U32) (signed : Bool) (digits : Slice U8)
    (h0 : instT.SIZE.val * 2 ≤ Usize.max) (h1 : 0 < instT.SIZE.val) :
    can_not_overflow instT radix signed digits ⦃ b =>
      b = (radix.val ≤ 16 ∧ digits.length ≤ instT.SIZE.val * 2 - signed.toNat : Bool) ⦄ := by
  have := signed.toNat_le
  unfold can_not_overflow
  step*

/-- For a given type, the size is known: there is no hypothesis left. -/
theorem can_not_overflow_i16_spec (digits : Slice U8) :
    can_not_overflow core.marker.SizedI16 10#u32 true digits ⦃ b =>
      b = (digits.length ≤ 3 : Bool) ⦄ := by
  unfold can_not_overflow
  step*

theorem recursive_spec (n : U32) (h : n.val * instT.SIZE.val ≤ Usize.max) :
    recursive instT n ⦃ s => s.val = n.val * instT.SIZE.val ⦄ := by
  have hn : n.val ≠ 0 → n.val * instT.SIZE.val = (n.val - 1) * instT.SIZE.val + instT.SIZE.val := by
    intro h; rw [← Nat.succ_mul]; congr 1; omega
  unfold recursive
  step*
termination_by n.val
decreasing_by scalar_decr_tac

theorem Buffer.bytes_spec (b : Buffer T) (h : b.len.val * instT.SIZE.val ≤ Usize.max) :
    Buffer.bytes instT b ⦃ s => s.val = b.len.val * instT.SIZE.val ⦄ := by
  unfold Buffer.bytes
  step*

end size_of_generic
