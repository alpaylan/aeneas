module
public import Aeneas.Std.Float.IEEE.Log2
@[expose] public section

/-!
# Integer square root, computable by the kernel

Newton's iteration from above, by structural recursion on an explicit fuel. It needs no
well-founded recursion, which the kernel does not reduce well.

Starting from `x₀ = 2^(⌊log₂ n⌋/2 + 1) > √n`, the iterates decrease strictly until they reach
`⌊√n⌋`, and the first non-decreasing step stops there. The error at least halves on every step,
so `log₂ n + 4` steps is more fuel than is ever needed. The fuel bound is tested exhaustively and
on random large inputs in the L2a harness; its proof belongs to the lemma library (M2).
-/

namespace Aeneas.Std.IEEE

/-- One Newton run with `fuel` steps from the over-estimate `x`. -/
def isqrtIter : (fuel n x : Nat) → Nat
  | 0, _, x => x
  | fuel + 1, n, x =>
    let y := (x + n / x) / 2
    if y < x then isqrtIter fuel n y else x

/-- `⌊√n⌋`. -/
def isqrt (n : Nat) : Nat :=
  if n = 0 then 0 else isqrtIter (log2 n + 4) n (2 ^ (log2 n / 2 + 1))

end Aeneas.Std.IEEE
