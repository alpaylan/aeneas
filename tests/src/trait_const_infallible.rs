//@ [!lean] skip
#![feature(register_tool, trusted_random_access, min_specialization)]
#![register_tool(verify)]
//! The constants of the traits live in the `Result` monad, as evaluating them can fail, except if
//! the model of the trait has a field which doesn't: `MAY_HAVE_SIDE_EFFECT : Bool`, in the model of
//! `TrustedRandomAccessNoCoerce`. The code which reads the constant and the implementations of the
//! trait then use it as a value.

use std::iter::TrustedRandomAccessNoCoerce;

pub trait HasLimit {
    const LIMIT: u32;
}

impl HasLimit for u8 {
    const LIMIT: u32 = 3;
}

/// `LIMIT` may fail, `MAY_HAVE_SIDE_EFFECT` doesn't
pub fn limit<I: TrustedRandomAccessNoCoerce, L: HasLimit>(_i: &I, _l: L) -> u32 {
    if I::MAY_HAVE_SIDE_EFFECT {
        0
    } else {
        L::LIMIT
    }
}

pub struct Pure;
pub struct Effect;

unsafe impl TrustedRandomAccessNoCoerce for Pure {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

unsafe impl TrustedRandomAccessNoCoerce for Effect {
    const MAY_HAVE_SIDE_EFFECT: bool = !<Pure as TrustedRandomAccessNoCoerce>::MAY_HAVE_SIDE_EFFECT;
}

#[verify::test]
pub fn test_limit() {
    assert!(limit(&Pure, 0u8) == 3);
    assert!(limit(&Effect, 0u8) == 0);
}

#[cfg(test)]
mod tests {
    #[test]
    fn native() {
        super::test_limit()
    }
}
