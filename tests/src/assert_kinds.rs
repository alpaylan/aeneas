//@ [!lean] skip
//@ [lean] subdir=AssertKinds
//! The failure of each kind of Rust built-in check. Rust panics through a dedicated entry point
//! per check (`panic_bounds_check`, `panic_const_add_overflow`, `panic_const_div_by_zero`, ...),
//! and the translation fails with the matching error: `arrayOutOfBounds`, `integerOverflow`,
//! `divisionByZero` (also for a remainder). An `assert!` fails with `assertionFailure`.
//!
//! Some checks reach Aeneas as an assert (e.g. the bounds check of an array assignment), others
//! are folded by Charon into the operation that performs them (e.g. `x + y`); both must fail
//! with the same error. The cargo tests below check, exhaustively, which inputs panic and with
//! which message; `tests/lean/AssertKinds/Properties.lean` checks the same table on the
//! translation. The checks without a dedicated error (misaligned or null pointer dereference,
//! invalid enum construction, coroutine resumption) guard code Aeneas does not translate.
//! (`v[0] = -x` is not here: Charon keeps its overflow check as an assert and turns the negation
//! into a wrapping one, which Aeneas does not support on signed integers yet.)

pub fn arr_read(a: [u8; 4], i: usize) -> u8 {
    a[i]
}

pub fn arr_write(mut a: [u8; 4], i: usize, x: u8) -> [u8; 4] {
    a[i] = x;
    a
}

/// A bounds check, then an overflow check.
pub fn arr_add_assign(mut a: [u8; 4], i: usize, x: u8) -> [u8; 4] {
    a[i] += x;
    a
}

/// With a generic element type (whose old value must be dropped) the bounds check stays an
/// assert in the LLBC.
pub fn arr_write_generic<T, const N: usize>(mut a: [T; N], i: usize, x: T) -> [T; N] {
    a[i] = x;
    a
}

pub fn arr_write4(a: [u8; 4], i: usize, x: u8) -> [u8; 4] {
    arr_write_generic(a, i, x)
}

/// Storing into a `Vec` element: the checks of the right-hand side happen before the
/// `IndexMut` call, so they stay asserts in the LLBC.
pub fn vec_store_add(mut v: Vec<u8>, x: u8, y: u8) -> Vec<u8> {
    v[0] = x + y;
    v
}

pub fn vec_store_div(mut v: Vec<i8>, x: i8, y: i8) -> Vec<i8> {
    v[0] = x / y;
    v
}

pub fn vec_store_rem(mut v: Vec<i8>, x: i8, y: i8) -> Vec<i8> {
    v[0] = x % y;
    v
}

pub fn vec_store_shl(mut v: Vec<u8>, x: u8, y: u32) -> Vec<u8> {
    v[0] = x << y;
    v
}

pub fn slice_read(s: &[u8], i: usize) -> u8 {
    s[i]
}

pub fn slice_write(s: &mut [u8], i: usize, x: u8) {
    s[i] = x
}

pub fn add(x: u8, y: u8) -> u8 {
    x + y
}

pub fn sub(x: u8, y: u8) -> u8 {
    x - y
}

pub fn mul(x: u8, y: u8) -> u8 {
    x * y
}

pub fn neg(x: i8) -> i8 {
    -x
}

pub fn div(x: i8, y: i8) -> i8 {
    x / y
}

pub fn rem(x: i8, y: i8) -> i8 {
    x % y
}

pub fn shl(x: u8, y: u32) -> u8 {
    x << y
}

pub fn shr(x: i8, y: u32) -> i8 {
    x >> y
}

pub fn user_assert(x: u8) {
    assert!(x != 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    /// The failure kinds, named as the Lean errors.
    #[derive(Debug, PartialEq, Clone, Copy)]
    enum Kind {
        ArrayOutOfBounds,
        IntegerOverflow,
        DivisionByZero,
        AssertionFailure,
    }
    use Kind::*;

    /// `None` if `f` returns, else the kind of its panic, read from the panic message of the
    /// check's entry point.
    fn run<R>(f: impl FnOnce() -> R) -> Option<Kind> {
        let r = catch_unwind(AssertUnwindSafe(f));
        let e = r.err()?;
        let msg = e
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap();
        Some(if msg.starts_with("index out of bounds") {
            ArrayOutOfBounds
        } else if msg.starts_with("attempt to divide by zero")
            || msg.starts_with("attempt to calculate the remainder with a divisor of zero")
        {
            DivisionByZero
        } else if msg.starts_with("attempt to") && msg.contains("overflow") {
            IntegerOverflow
        } else if msg.starts_with("assertion failed") {
            AssertionFailure
        } else {
            panic!("unexpected panic message: {msg}")
        })
    }

    fn bounds(i: usize, len: usize) -> Option<Kind> {
        (i >= len).then_some(ArrayOutOfBounds)
    }

    fn overflow(v: i64, lo: i64, hi: i64) -> Option<Kind> {
        (v < lo || v > hi).then_some(IntegerOverflow)
    }

    // The tables, also in `tests/lean/AssertKinds/Properties.lean`.
    #[test]
    fn kinds() {
        std::panic::set_hook(Box::new(|_| {}));
        let a = [1u8, 2, 3, 4];
        for i in 0..8usize {
            assert_eq!(run(|| arr_read(a, i)), bounds(i, 4));
            assert_eq!(run(|| arr_write(a, i, 9)), bounds(i, 4));
            assert_eq!(run(|| arr_write4(a, i, 9)), bounds(i, 4));
            for x in 0..=255u8 {
                let k = bounds(i, 4).or_else(|| overflow(a[i] as i64 + x as i64, 0, 255));
                assert_eq!(run(|| arr_add_assign(a, i, x)), k);
            }
            assert_eq!(run(|| slice_read(&a[..3], i)), bounds(i, 3));
            assert_eq!(run(|| slice_write(&mut [0u8; 3], i, 9)), bounds(i, 3));
        }
        for x in 0..=255u8 {
            for y in 0..=255u8 {
                let (x64, y64) = (x as i64, y as i64);
                assert_eq!(run(|| add(x, y)), overflow(x64 + y64, 0, 255));
                assert_eq!(run(|| sub(x, y)), overflow(x64 - y64, 0, 255));
                assert_eq!(run(|| mul(x, y)), overflow(x64 * y64, 0, 255));
                assert_eq!(
                    run(|| vec_store_add(vec![0], x, y)),
                    overflow(x64 + y64, 0, 255)
                );
            }
        }
        for x in -128..=127i8 {
            assert_eq!(run(|| neg(x)), overflow(-(x as i64), -128, 127));
            for y in -128..=127i8 {
                let k = if y == 0 {
                    Some(DivisionByZero)
                } else {
                    overflow(x as i64 / y as i64, -128, 127)
                };
                assert_eq!(run(|| div(x, y)), k);
                assert_eq!(run(|| rem(x, y)), k);
                assert_eq!(run(|| vec_store_div(vec![0], x, y)), k);
                assert_eq!(run(|| vec_store_rem(vec![0], x, y)), k);
            }
        }
        for x in 0..=255u8 {
            for y in 0..40u32 {
                assert_eq!(run(|| shl(x, y)), (y >= 8).then_some(IntegerOverflow));
                assert_eq!(
                    run(|| vec_store_shl(vec![0], x, y)),
                    (y >= 8).then_some(IntegerOverflow)
                );
                assert_eq!(run(|| shr(x as i8, y)), (y >= 8).then_some(IntegerOverflow));
            }
            assert_eq!(run(|| user_assert(x)), (x == 0).then_some(AssertionFailure));
        }
        let _ = std::panic::take_hook();
    }
}
