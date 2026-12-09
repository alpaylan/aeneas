module
public import Aeneas
public import PanicsAsFailures.PanicsAsFailures
public meta import PanicsAsFailures.PanicsAsFailures
public section

open Aeneas Aeneas.Std Result

/-! The translation fails on exactly the inputs where the Rust functions panic: the predicates
are those of the native test `panic_sets` (`tests/src/panics_as_failures.rs`), checked here on
every input. -/

namespace panics_as_failures

/-- Does the computation fail (with any error)? -/
def fails {α : Type} (r : Result α) : Bool :=
  match r.match with
  | .vis _ _ => true
  | _ => false

/-- `p` holds for every `u8`. -/
def allU8 (p : Std.U8 → Bool) : Bool :=
  (List.range 256).all fun i => p ⟨BitVec.ofNat _ i⟩

#guard allU8 fun x => allU8 fun y => fails (fmt_panic x y) == decide (x.val > y.val)
#guard allU8 fun x => fails (assert_msg x) == decide (x.val % 3 = 0)
#guard allU8 fun x => fails (unreachable_msg x) == decide (x.val % 4 = 3)
#guard allU8 fun x => fails (nounwind x) == decide (x.val = 7)
#guard allU8 fun x => fails (message_call x) == decide (x.val ≥ 200)
#guard allU8 fun x => fails (message_arith x) == decide (x.val ≥ 100)

/-- The error of a failure. -/
def error? {α : Type} (r : Result α) : Option Error :=
  match r.match with
  | .vis (.fail e) _ => some e
  | _ => none

-- `unreachable!` is the failure `fail panic`: the message is not part of it.
#guard error? (unreachable_msg 3#u8) == some .panic

end panics_as_failures
