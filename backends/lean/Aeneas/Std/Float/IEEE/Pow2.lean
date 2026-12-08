module
@[expose] public section

/-!
# Powers of two in compiled code

The core computes with powers of two everywhere (`2 ^ m`, `n % 2 ^ k`, the format constants).
The runtime's `Nat.pow` (`lean_nat_pow`) and `Nat.shiftLeft` (`lean_nat_shiftl`) go through GMP
for every call, even when the result is a small number: in a compiled float operation, that was
most of the time. `Nat.powFast` is `Nat.pow` with `2 ^ e` for `e < 63` computed by a machine
shift (`UInt64`, whose result is a scalar `Nat`), and `@[csimp]` makes compiled code that imports this
module call it instead of `Nat.pow`. `b ^ e` elaborates to the instance `instNatPowNat`, which the
compiler unfolds only after the `csimp` replacement, so the instance is replaced too. The kernel
and proofs are unaffected: they see `Nat.pow`.
-/

namespace Nat

/-- `b ^ e`, computed by a shift when `b = 2`. Its body is compiled before `pow_eq_powFast`
exists, so the `b ^ e` below is the runtime's `Nat.pow`. -/
def powFast (b e : Nat) : Nat :=
  if b = 2 ∧ e < 63 then ((1 : UInt64) <<< e.toUInt64).toNat else b ^ e

theorem two_pow_eq_uint64 {e : Nat} (h : e < 63) : ((1 : UInt64) <<< e.toUInt64).toNat = 2 ^ e := by
  rw [UInt64.toNat_shiftLeft]
  have he : e.toUInt64.toNat % 64 = e := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  rw [he, UInt64.toNat_one, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

@[csimp] theorem pow_eq_powFast : @Nat.pow = @Nat.powFast := by
  funext b e
  unfold powFast
  split
  · next h => obtain ⟨rfl, h⟩ := h; exact (two_pow_eq_uint64 h).symm
  · rfl

/-- `instNatPowNat` (the instance behind `b ^ e` on `Nat`) with `powFast`. -/
@[instance_reducible] def instNatPowNatFast : NatPow Nat := ⟨Nat.powFast⟩

@[csimp] theorem instNatPowNat_eq_fast : @instNatPowNat = @instNatPowNatFast := by
  unfold instNatPowNatFast
  rw [← pow_eq_powFast]
  rfl

end Nat
