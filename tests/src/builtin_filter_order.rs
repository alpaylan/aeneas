//@ [!lean] skip
//@ [lean] aeneas-args=-builtin core::mem::replace -no-builtin core::mem::*
//! The last filter which selects a builtin decides: `-no-builtin core::mem::*` comes after
//! `-builtin core::mem::replace`, so both `core::mem::replace` and `core::mem::swap` are extracted
//! as external definitions. `core::cmp::min`, selected by no filter, stays a builtin.

pub fn replace(x: &mut u32, y: u32) -> u32 {
    core::mem::replace(x, y)
}

pub fn swap(x: &mut u32, y: &mut u32) {
    core::mem::swap(x, y)
}

pub fn min(x: u32, y: u32) -> u32 {
    core::cmp::min(x, y)
}
