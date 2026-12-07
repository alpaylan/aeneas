//@ [!lean] skip
//@ [lean] aeneas-args=-no-builtin core::num::{u32}::checked_add
//! `-no-builtin PATTERN` without `::*` selects one builtin: `u32::checked_add` is extracted as
//! an external definition, while `u32::wrapping_add` and `u64::checked_add` still map to the
//! models of the library.

pub fn checked(x: u32, y: u32) -> Option<u32> {
    x.checked_add(y)
}

pub fn checked64(x: u64, y: u64) -> Option<u64> {
    x.checked_add(y)
}

pub fn wrapping(x: u32, y: u32) -> u32 {
    x.wrapping_add(y)
}
