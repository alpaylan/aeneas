//@ [!borrow-check] skip
//@ charon-args=--extract-opaque-bodies --remove-adt-clauses --remove-unused-clauses
//@ charon-args=--start-from=crate::in_range
//@ charon-args=--opaque=core::fmt::* --opaque=core::iter::* --opaque=core::str::*
//@ charon-args=--opaque=core::slice::* --opaque=core::array::* --opaque=core::hash::*
//@ charon-args=--opaque=core::panicking::* --opaque=alloc::* --opaque=std::*
//@ [borrow-check] aeneas-args=-no-builtin core::num::*
//! `RangeBounds::contains` and `RangeBounds::is_empty` translated from source, as in
//! `tests/src/from_ascii_from_source.rs`: their matches on the bounds of the range, which borrow
//! the range, are borrow-checked by the symbolic interpreter.
//!
//! The same bodies are translated to Lean and evaluated on small examples in
//! `tests/src/join_shared_borrows.rs`. The translation of this file to Lean does not compile yet:
//! `core::cmp::Ordering::as_raw` reads the discriminant of `Ordering`, which the Lean library
//! models without an instance of `Discriminant`, and the calls to `RangeInclusive::new` are
//! translated as calls which can't fail (its extracted body can't fail), while its model in the
//! Lean library returns a `Result`.

pub fn in_range(n: i128) -> bool {
    (-255i128..=0).contains(&n)
}
