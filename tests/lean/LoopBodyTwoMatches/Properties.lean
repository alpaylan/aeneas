module
public import Aeneas
public import LoopBodyTwoMatches.LoopBodyTwoMatches
public section

open Aeneas Aeneas.Std Result ControlFlow

/-! Lean can't generate the equational theorems of `two_matches_loop.body`. The `rust_loop_body`
attribute then registers the body to be unfolded: `simp only [rust_loop_body]` still unfolds it. -/

namespace loop_body_two_matches

theorem two_matches_loop.body_done (x s : Std.U32) (h : ¬ s < 1#u32) :
    two_matches_loop.body x s = ok (done s) := by
  simp only [rust_loop_body]
  simp [h]

end loop_body_two_matches
