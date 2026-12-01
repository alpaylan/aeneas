//@ [lean,borrow-check] skip
//@ [coq,fstar] subdir=misc
//! `checked_neg` is only modelled in the Lean library: in F* and Coq, it
//! must stay an external (assumed) function, like before the Lean model was
//! added, and not refer to an `I32_checked_neg` that the library doesn't
//! define.

pub fn i32_checked_neg(x: i32) -> Option<i32> {
    x.checked_neg()
}

pub fn u64_checked_neg(x: u64) -> Option<u64> {
    x.checked_neg()
}
