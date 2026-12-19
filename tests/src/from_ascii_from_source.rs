//@ [!lean] skip
//@ charon-args=--extract-opaque-bodies --remove-adt-clauses --remove-unused-clauses
//@ charon-args=--start-from=crate::parse_i16
//@ charon-args=--opaque=core::fmt::* --opaque=core::iter::* --opaque=core::str::*
//@ charon-args=--opaque=core::slice::* --opaque=core::array::* --opaque=core::hash::*
//@ charon-args=--opaque=core::panicking::* --opaque=alloc::* --opaque=std::*
//@ [lean] aeneas-args=-no-builtin core::num::*
//! `core::num::{i16}::from_ascii_bytes_radix_impl` translated from source: Charon extracts the
//! bodies of the library (`--extract-opaque-bodies`, except in the modules made opaque), and
//! Aeneas translates the integer methods instead of mapping them to the models of the library
//! (`-no-builtin core::num::*`). The intrinsics they call have no model: they are external
//! definitions (axioms).
//!
//! The arms of the match on the sign borrow `src` or a subslice of it, and the loops on the digits
//! follow: the same shape is evaluated on small examples in `tests/src/join_shared_borrows.rs`.

pub fn parse_i16(src: &[u8]) -> Option<i16> {
    match i16::from_ascii_bytes_radix(src, 10) {
        Ok(v) => Some(v),
        Err(_) => None,
    }
}
