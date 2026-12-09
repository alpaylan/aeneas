//@ [!lean] skip
//@ [lean] aeneas-args=-no-builtin core::* -builtin core::mem::replace
//! `-builtin PATTERN` after `-no-builtin`: `core::mem::replace` still maps to the model of the
//! library (`core.mem.replace`), while `core::mem::swap`, selected only by `-no-builtin core::*`,
//! is extracted as an external definition (Charon gives it no body here).

pub fn replace(x: &mut u32, y: u32) -> u32 {
    core::mem::replace(x, y)
}

pub fn swap(x: &mut u32, y: &mut u32) {
    core::mem::swap(x, y)
}
