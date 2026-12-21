//@ [!lean] skip
//! The metadata of a borrowed slice is its length.
//!
//! rustc reads the length of a slice with `PtrMetadata` (Charon: the place `s.metadata`) in
//! the slice patterns: the length tests, and the bounds of a `rest @ ..` subslice. The same
//! operation is in the bodies of the standard library that `-no-builtin` translates, for
//! instance `core::num::{i16}::from_ascii_bytes_radix_impl`. Aeneas evaluates `p.metadata`, for
//! `p : &[T]` or `p : &mut [T]`, as the length of the slice `*p` (`Slice.len` in Lean).

/// Length tests and the bounds of `rest`, on a shared borrow
pub fn first_or_len(s: &[u8]) -> usize {
    match s {
        [] => 0,
        [x] => *x as usize,
        [_, rest @ ..] => rest.len(),
    }
}

/// The patterns of `from_ascii_bytes_radix_impl`, whose arms return subslices of `src`
pub fn sign(src: &[u8]) -> Option<(bool, &[u8])> {
    match src {
        [b'+' | b'-'] => None,
        [b'+', rest @ ..] => Some((true, rest)),
        [b'-', rest @ ..] => Some((false, rest)),
        _ => Some((true, src)),
    }
}

/// A length test on a mutable borrow
pub fn incr_first(s: &mut [u8]) {
    if let [x, ..] = s {
        *x = x.wrapping_add(1);
    }
}

/// A length test in a loop, on a borrow updated by each iteration
pub fn sum(mut digits: &[u8]) -> u32 {
    let mut result = 0u32;
    while let [c, rest @ ..] = digits {
        result = result.wrapping_add(*c as u32);
        digits = rest;
    }
    result
}

/// A slice of a local array: Aeneas has no concrete slice values, and the length is the one of
/// the symbolic slice `Array.to_slice` returns
pub fn array_first() -> u8 {
    let a = [1u8, 2, 3];
    let s: &[u8] = &a;
    match s {
        [x, ..] => *x,
        [] => 0,
    }
}

/// A mutable slice of an array
pub fn array_mut_first(a: &mut [u8; 4]) {
    let s: &mut [u8] = a;
    if let [x, ..] = s {
        *x = 0;
    }
}
