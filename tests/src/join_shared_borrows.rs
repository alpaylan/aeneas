//@ [!lean] skip
//@ [lean] subdir=JoinSharedBorrows
#![feature(register_tool)]
#![register_tool(verify)]
//! Joins after matches whose arms hold different shared borrows.
//!
//! When the arms of a `match` borrow from different places, the join after the match introduces
//! region abstractions which hold the borrows of all the arms. The join of a loop which follows,
//! or of a further match, then merges region abstractions. The shapes below come from bodies of
//! the standard library which `-no-builtin` translates (see `tests/src/from_ascii_from_source.rs`
//! and `tests/src/range_bounds_from_source.rs`).
//!
//! The functions are checked exhaustively on small domains against closed forms: in Rust by the
//! native test `exhaustive` below, and on the translation by the `#guard`s of
//! `tests/lean/JoinSharedBorrows/Properties.lean`.

/// The decimal digit `c`.
fn to_digit(c: u8) -> Option<i8> {
    let d = c.wrapping_sub(b'0');
    if d < 10 { Some(d as i8) } else { None }
}

/// A decimal number, with the patterns and the loops of `core::num::from_ascii_bytes_radix_impl`.
///
/// The arms of the match borrow `src` or a subslice of it, one of them under a guard: the
/// contexts joined after the match hold several region abstractions borrowing from the shared
/// loan of `src`, which the join of the loop merges. Their union holds the shared borrow of `src`
/// twice, with the same projection marker.
pub fn parse_i8(src: &[u8], is_signed: bool) -> Option<i8> {
    if src.is_empty() {
        return None;
    }
    let (is_positive, mut digits) = match src {
        [b'+' | b'-'] => return None,
        [b'+', rest @ ..] => (true, rest),
        [b'-', rest @ ..] if is_signed => (false, rest),
        _ => (true, src),
    };
    let mut result: i8 = 0;
    if is_positive {
        while let [c, rest @ ..] = digits {
            let mul = result.checked_mul(10);
            let x = match to_digit(*c) {
                Some(x) => x,
                None => return None,
            };
            result = match mul {
                Some(r) => r,
                None => return None,
            };
            result = match result.checked_add(x) {
                Some(r) => r,
                None => return None,
            };
            digits = rest;
        }
    } else {
        while let [c, rest @ ..] = digits {
            let mul = result.checked_mul(10);
            let x = match to_digit(*c) {
                Some(x) => x,
                None => return None,
            };
            result = match mul {
                Some(r) => r,
                None => return None,
            };
            result = match result.checked_sub(x) {
                Some(r) => r,
                None => return None,
            };
            digits = rest;
        }
    }
    Some(result)
}

#[verify::test]
pub fn parse_i8_tests() {
    assert!(matches!(parse_i8(b"", true), None));
    assert!(matches!(parse_i8(b"+", true), None));
    assert!(matches!(parse_i8(b"-", true), None));
    assert!(matches!(parse_i8(b"0", true), Some(0)));
    assert!(matches!(parse_i8(b"+12", true), Some(12)));
    assert!(matches!(parse_i8(b"-12", true), Some(-12)));
    assert!(matches!(parse_i8(b"-12", false), None));
    assert!(matches!(parse_i8(b"127", true), Some(127)));
    assert!(matches!(parse_i8(b"128", true), None));
    assert!(matches!(parse_i8(b"-128", true), Some(-128)));
    assert!(matches!(parse_i8(b"-129", true), None));
    assert!(matches!(parse_i8(b"1a", true), None));
    assert!(matches!(parse_i8(b"+-1", true), None));
}

/// The value of `o` if there is one, else `src`, then `src` in the following iterations.
///
/// The contexts joined after the match hold a region abstraction for `o` and one for `d`, each
/// borrowing from both `o` and `src`; the join of the loop merges the abstractions of the two
/// contexts crosswise: each of the two merged abstractions holds a shared loan whose shared borrow
/// is in the other one.
pub fn sum_first_or_src(o: Option<&u32>, src: &u32, n: u32) -> u32 {
    let mut d = match o {
        Some(r) => r,
        _ => src,
    };
    let mut acc = 0;
    let mut i = 0;
    while i < n {
        acc += *d;
        d = src;
        i += 1;
    }
    acc
}

#[verify::test]
pub fn sum_first_or_src_tests() {
    assert!(sum_first_or_src(None, &3, 0) == 0);
    assert!(sum_first_or_src(None, &3, 2) == 6);
    assert!(sum_first_or_src(Some(&5), &3, 1) == 5);
    assert!(sum_first_or_src(Some(&5), &3, 3) == 11);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The words over `alphabet` of length at most `len`.
    fn words(alphabet: &[u8], len: usize) -> Vec<Vec<u8>> {
        let mut all = vec![vec![]];
        let mut last: Vec<Vec<u8>> = vec![vec![]];
        for _ in 0..len {
            last = last
                .iter()
                .flat_map(|w| {
                    alphabet.iter().map(move |c| {
                        let mut w = w.clone();
                        w.push(*c);
                        w
                    })
                })
                .collect();
            all.extend(last.iter().cloned());
        }
        all
    }

    /// The value of a decimal number with an optional sign (`-` only if `is_signed`), if it is in
    /// the range of `i8`: the closed form of `tests/lean/JoinSharedBorrows/Properties.lean`.
    fn decimal(s: &[u8], is_signed: bool) -> Option<i8> {
        let (negative, digits) = match s {
            [b'+', ds @ ..] => (false, ds),
            [b'-', ds @ ..] if is_signed => (true, ds),
            _ => (false, s),
        };
        if digits.is_empty() || !digits.iter().all(|c| c.is_ascii_digit()) {
            return None;
        }
        let v = digits
            .iter()
            .fold(0i64, |acc, c| acc * 10 + (c - b'0') as i64);
        i8::try_from(if negative { -v } else { v }).ok()
    }

    /// The closed forms of the functions, on small domains (checked on the translation by the
    /// `#guard`s of `tests/lean/JoinSharedBorrows/Properties.lean`).
    #[test]
    fn exhaustive() {
        // `parse_i8` is `decimal`, which is `i8::from_str_radix(_, 10)` except that the latter
        // also takes the sign `-` of the unsigned numbers
        for w in words(b"+-01278a", 4) {
            for is_signed in [false, true] {
                let s = std::str::from_utf8(&w).unwrap();
                let std = if !is_signed && w.first() == Some(&b'-') {
                    None
                } else {
                    i8::from_str_radix(s, 10).ok()
                };
                assert_eq!(decimal(&w, is_signed), std, "{s:?} {is_signed}");
                assert_eq!(parse_i8(&w, is_signed), std, "{s:?} {is_signed}");
            }
        }
        // `sum_first_or_src` adds the first value then `n - 1` times `src`
        for o in [None, Some(0), Some(1), Some(5)] {
            for src in 0..4u32 {
                for n in 0..4u32 {
                    let expected = match n {
                        0 => 0,
                        _ => o.unwrap_or(src) + (n - 1) * src,
                    };
                    assert_eq!(sum_first_or_src(o.as_ref(), &src, n), expected);
                }
            }
        }
    }
}
