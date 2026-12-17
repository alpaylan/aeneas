//@ [!lean] skip
//@ [lean] known-failure
//@ charon-args=--mir=optimized
//! A transmute from an integer to `Option<W>`, where `W` is a `#[repr(transparent)]` struct around
//! a pattern type which rejects a value other than `0`, is not translated: the layout rule of
//! `tests/src/nonzero_niche.rs` (`0` is `None`) holds for the niche types of `NonZero` only. Here
//! the pattern `u8 is 0..=254` rejects `255`, which rustc uses for `None`: the cargo test checks
//! it.
#![feature(pattern_types)]
use std::pat::pattern_type;

#[repr(transparent)]
pub struct NotMax(pattern_type!(u8 is 0..=254));

pub fn not_max(n: u8) -> Option<NotMax> {
    // SAFETY: `Option<NotMax>` has the layout of `u8`, with `255` for `None`
    unsafe { core::mem::transmute(n) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn none_is_255() {
        for n in u8::MIN..=u8::MAX {
            assert_eq!(not_max(n).is_none(), n == 255);
        }
    }
}
