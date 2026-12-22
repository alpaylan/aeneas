//@ [!lean] skip
//! The methods `__chaining_less` and `__chaining_greater` of `PartialOrd`, which the comparisons
//! of the tuples call: `Continue(())` if the values are equal, and otherwise `Break(a < b)` (resp.
//! `Break(a > b)`), which is `Break(false)` if they are not comparable. We check, exhaustively on
//! small domains and against a specification which doesn't use `partial_cmp`:
//! - their default implementations, which use `partial_cmp`, on a partial order (called directly
//!   and through the trait);
//! - the implementations of the integers in the Lean model (through the trait);
//! - the implementation for the shared borrows, which calls the one of the borrowed type;
//! - a lexicographic comparison which chains them, as the tuples do.
#![feature(register_tool)]
#![register_tool(verify)]
#![feature(partial_ord_chaining_methods)]

use std::cmp::Ordering;
use std::ops::ControlFlow;
use std::ops::ControlFlow::{Break, Continue};

/// Pairs ordered componentwise: two pairs are not comparable when each has a component greater
/// than the other's
#[derive(Clone, Copy)]
pub struct Pair {
    pub x: u8,
    pub y: u8,
}

pub fn pair_eq(a: &Pair, b: &Pair) -> bool {
    a.x == b.x && a.y == b.y
}

impl PartialEq for Pair {
    fn eq(&self, other: &Pair) -> bool {
        pair_eq(self, other)
    }
}

impl PartialOrd for Pair {
    fn partial_cmp(&self, other: &Pair) -> Option<Ordering> {
        if pair_eq(self, other) {
            Some(Ordering::Equal)
        } else if self.x <= other.x && self.y <= other.y {
            Some(Ordering::Less)
        } else if self.x >= other.x && self.y >= other.y {
            Some(Ordering::Greater)
        } else {
            None
        }
    }
}

/// Through the trait
pub fn chaining_less<T: PartialOrd>(a: &T, b: &T) -> ControlFlow<bool> {
    a.__chaining_less(b)
}

/// Through the trait
pub fn chaining_greater<T: PartialOrd>(a: &T, b: &T) -> ControlFlow<bool> {
    a.__chaining_greater(b)
}

/// Directly: the default implementation
pub fn pair_chaining_less(a: &Pair, b: &Pair) -> ControlFlow<bool> {
    a.__chaining_less(b)
}

/// Directly: the default implementation
pub fn pair_chaining_greater(a: &Pair, b: &Pair) -> ControlFlow<bool> {
    a.__chaining_greater(b)
}

/// `a < b` on the pairs of values, lexicographically, by chaining the comparisons of the
/// components as the tuples do
pub fn lex_lt<T: PartialOrd>(a: &(T, T), b: &(T, T)) -> bool {
    match a.0.__chaining_less(&b.0) {
        Break(r) => r,
        Continue(()) => a.1 < b.1,
    }
}

/// `a > b` on the pairs of values, lexicographically (see [lex_lt])
pub fn lex_gt<T: PartialOrd>(a: &(T, T), b: &(T, T)) -> bool {
    match a.0.__chaining_greater(&b.0) {
        Break(r) => r,
        Continue(()) => a.1 > b.1,
    }
}

/// The specification of the chaining methods, from the equality of the values and from whether
/// they are ordered (`a < b` for `__chaining_less`, `a > b` for `__chaining_greater`)
pub fn spec(eq: bool, ordered: bool) -> ControlFlow<bool> {
    if eq {
        Continue(())
    } else {
        Break(ordered)
    }
}

/// `a < b` on the pairs (componentwise), without `partial_cmp`
pub fn pair_lt(a: &Pair, b: &Pair) -> bool {
    !pair_eq(a, b) && a.x <= b.x && a.y <= b.y
}

/// `a > b` on the pairs (componentwise), without `partial_cmp`
pub fn pair_gt(a: &Pair, b: &Pair) -> bool {
    pair_lt(b, a)
}

/// `a < b` on the pairs of integers, lexicographically
pub fn int_lex_lt(a: (u8, u8), b: (u8, u8)) -> bool {
    if a.0 == b.0 {
        a.1 < b.1
    } else {
        a.0 < b.0
    }
}

/// The equality of the results (`ControlFlow` implements `PartialEq`, but the Lean model doesn't)
pub fn same(a: ControlFlow<bool>, b: ControlFlow<bool>) -> bool {
    match (a, b) {
        (Continue(()), Continue(())) => true,
        (Break(a), Break(b)) => a == b,
        _ => false,
    }
}

/// The pairs whose components are smaller than `n`, by index
pub fn pair_of(n: u8, i: u8) -> Pair {
    Pair { x: i / n, y: i % n }
}

/// The chaining methods on the pairs of `{0, 1, 2}²`, which contains incomparable pairs
#[verify::test]
pub fn test_pairs() {
    let mut i = 0;
    while i < 9 {
        let a = pair_of(3, i);
        let mut j = 0;
        while j < 9 {
            let b = pair_of(3, j);
            let eq = pair_eq(&a, &b);
            let less = spec(eq, pair_lt(&a, &b));
            let greater = spec(eq, pair_gt(&a, &b));
            assert!(same(pair_chaining_less(&a, &b), less));
            assert!(same(pair_chaining_greater(&a, &b), greater));
            assert!(same(chaining_less(&a, &b), less));
            assert!(same(chaining_greater(&a, &b), greater));
            // The implementation for the shared borrows
            assert!(same(chaining_less(&&a, &&b), less));
            assert!(same(chaining_greater(&&a, &&b), greater));
            j += 1;
        }
        i += 1;
    }
}

/// The chaining methods on the integers of `[0, 8)`
#[verify::test]
pub fn test_integers() {
    let mut a: u8 = 0;
    while a < 8 {
        let mut b: u8 = 0;
        while b < 8 {
            assert!(same(chaining_less(&a, &b), spec(a == b, a < b)));
            assert!(same(chaining_greater(&a, &b), spec(a == b, a > b)));
            b += 1;
        }
        a += 1;
    }
}

/// The lexicographic comparisons of the pairs of pairs of `{0, 1}²`, and of the pairs of integers
/// of `{0, 1, 2}`
#[verify::test]
pub fn test_lexicographic() {
    let mut i = 0;
    while i < 16 {
        let a = (pair_of(2, i / 4), pair_of(2, i % 4));
        let mut j = 0;
        while j < 16 {
            let b = (pair_of(2, j / 4), pair_of(2, j % 4));
            let eq0 = pair_eq(&a.0, &b.0);
            assert!(
                lex_lt(&a, &b)
                    == if eq0 {
                        pair_lt(&a.1, &b.1)
                    } else {
                        pair_lt(&a.0, &b.0)
                    }
            );
            assert!(
                lex_gt(&a, &b)
                    == if eq0 {
                        pair_gt(&a.1, &b.1)
                    } else {
                        pair_gt(&a.0, &b.0)
                    }
            );
            j += 1;
        }
        i += 1;
    }
    let mut i: u8 = 0;
    while i < 9 {
        let a = (i / 3, i % 3);
        let mut j: u8 = 0;
        while j < 9 {
            let b = (j / 3, j % 3);
            assert!(lex_lt(&a, &b) == int_lex_lt(a, b));
            assert!(lex_gt(&a, &b) == int_lex_lt(b, a));
            j += 1;
        }
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn exhaustive() {
        super::test_pairs();
        super::test_integers();
        super::test_lexicographic();
    }

    /// The specification of the lexicographic order on the integers is the order of the tuples
    #[test]
    fn int_lex_lt_is_tuple_lt() {
        for a in 0..4u8 {
            for b in 0..4u8 {
                for c in 0..4u8 {
                    for d in 0..4u8 {
                        assert_eq!(super::int_lex_lt((a, b), (c, d)), (a, b) < (c, d));
                    }
                }
            }
        }
    }
}
