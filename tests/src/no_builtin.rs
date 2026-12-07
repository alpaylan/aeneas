//@ [!lean] skip
//@ [lean] aeneas-args=-no-builtin core::num::*
//! `-no-builtin core::num::*`: the integer methods are not mapped to the models of the
//! library. Charon gives them no body here (no `--extract-opaque-bodies`), so they are
//! extracted as external definitions (axioms) instead of calls to `core.num.U32.checked_add`
//! and `core.num.U32.wrapping_add`. `core::cmp::min` is outside the filter and stays a
//! builtin.

pub fn checked(x: u32, y: u32) -> Option<u32> {
    x.checked_add(y)
}

pub fn wrapping(x: u32, y: u32) -> u32 {
    x.wrapping_add(y)
}

pub fn min(x: u32, y: u32) -> u32 {
    core::cmp::min(x, y)
}
