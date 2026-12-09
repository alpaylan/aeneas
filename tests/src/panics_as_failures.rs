//@ [!lean] skip
//@ [lean] subdir=PanicsAsFailures
#![feature(register_tool)]
#![register_tool(verify)]
#![feature(panic_internals)]
#![allow(internal_features)]
//! Panics are failures, and their messages are not computed (`PrePasses.panics_as_failures`).
//!
//! - Every entry point of the panic runtime ends the path with a panic: the lang items that
//!   Charon reconstructs (`panic!`, `assert!`, `unreachable!`), and the other functions of
//!   `core::panicking`, here `panic_nounwind`, which used to be a call to an external function.
//! - The message (the `core::fmt::Arguments` that `format_args!` builds before the call) is
//!   dropped: no `core::fmt` function appears in the translation.
//! - What the message reads stays when it may fail or diverge: the call to `half` and the
//!   addition in `message_arith`.
//!
//! `Properties.lean` checks, on every input, that the translation fails exactly where the Rust
//! function panics; the native tests below check the same predicates against rustc.

/// `panic!` with formatted arguments.
pub fn fmt_panic(x: u8, y: u8) -> u8 {
    if x > y {
        panic!("{} > {}", x, y)
    }
    y - x
}

/// `assert!` with a formatted message.
pub fn assert_msg(x: u8) -> u8 {
    assert!(x % 3 != 0, "{} is a multiple of 3", x);
    x / 3
}

/// `unreachable!` with a formatted message.
pub fn unreachable_msg(x: u8) -> u8 {
    match x % 4 {
        0 | 1 | 2 => x,
        r => unreachable!("remainder {}", r),
    }
}

/// An entry point which is not a lang item.
pub fn nounwind(x: u8) -> u8 {
    if x == 7 {
        core::panicking::panic_nounwind("seven")
    }
    x
}

fn half(x: u8) -> u8 {
    assert!(x % 2 == 0);
    x / 2
}

/// A message which calls a function: the call stays (it may panic or diverge first).
pub fn message_call(x: u8) -> u8 {
    if x >= 200 {
        panic!("half: {}", half(x))
    }
    x
}

/// A message which computes: the addition stays (it overflows first when `x >= 156`).
pub fn message_arith(x: u8) -> u8 {
    if x >= 100 {
        panic!("{}", x + 100)
    }
    x
}

#[verify::test]
pub fn test_panics_as_failures() {
    assert!(fmt_panic(3, 10) == 7);
    assert!(assert_msg(4) == 1);
    assert!(unreachable_msg(6) == 6);
    assert!(nounwind(8) == 8);
    assert!(message_call(199) == 199);
    assert!(message_arith(99) == 99);
}

#[cfg(test)]
mod tests {
    use std::panic::catch_unwind;

    fn panics<F: FnOnce() -> u8 + std::panic::UnwindSafe>(f: F) -> bool {
        catch_unwind(f).is_err()
    }

    /// The same predicates as `Properties.lean`, on every input. (`nounwind` aborts the process
    /// instead of unwinding, so `catch_unwind` can not observe it; it is checked on `8` above.)
    #[test]
    fn panic_sets() {
        std::panic::set_hook(Box::new(|_| {}));
        for x in 0..=255u8 {
            for y in 0..=255u8 {
                assert_eq!(panics(|| super::fmt_panic(x, y)), x > y);
            }
            assert_eq!(panics(|| super::assert_msg(x)), x % 3 == 0);
            assert_eq!(panics(|| super::unreachable_msg(x)), x % 4 == 3);
            assert_eq!(panics(|| super::message_call(x)), x >= 200);
            assert_eq!(panics(|| super::message_arith(x)), x >= 100);
        }
        super::test_panics_as_failures();
    }
}
