//@ [!borrow-check] skip
//@ [borrow-check] known-failure
//@ [borrow-check] aeneas-args=-log-error MainLogger
//@ charon-args=--opaque=crate::opaque --opaque=alloc::*
//! The fields of an opaque type are not known: a construct which needs them (building a value of
//! the type, reading one of its fields, matching on it) can't be translated. Each such construct
//! fails the function containing it, and only that function: the run goes on with the next one.
//! (Charon's helpers raised `Invalid_argument` on such a type, which aborted the whole run: the
//! first error below was the only one.)
//!
//! Each failing function below is followed by one which uses the same type without its fields,
//! and translates.

pub mod opaque {
    pub struct Pair(pub u32, pub u32);

    pub enum Choice {
        Left(u32),
        Right,
    }
}

use opaque::{Choice, Pair};
use std::borrow::Cow;

/// Fails: builds a value of the opaque struct.
pub fn build_struct(x: u32) -> Pair {
    Pair(x, x)
}

/// Translates: moves a value of the opaque struct.
pub fn pass_struct(p: Pair) -> Pair {
    p
}

/// Fails: builds a value of the opaque enum.
pub fn build_enum(x: u32) -> Choice {
    Choice::Left(x)
}

/// Fails: reads a field of the opaque struct.
pub fn read_field(p: &Pair) -> u32 {
    p.0
}

/// Fails: matches on the opaque enum.
pub fn match_enum(c: &Choice) -> u32 {
    match c {
        Choice::Left(x) => *x,
        Choice::Right => 0,
    }
}

/// Fails: `alloc::borrow::Cow` is opaque under `--opaque=alloc::*` (libdd-sampling's
/// `SamplingMechanism::to_cow` builds `Cow::Borrowed("-0")`).
pub fn borrowed_cow() -> Cow<'static, str> {
    Cow::Borrowed("-0")
}

/// Translates: borrows a value of the opaque enum.
pub fn borrow_enum(c: &Choice) -> &Choice {
    c
}
