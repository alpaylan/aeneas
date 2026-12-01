//@ [!lean] skip
//@ [lean] subdir=SignedRem
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the remainder on signed integers. Like the division, `MIN % -1`
//! overflows (and panics, in every build mode), and `MIN.checked_rem(-1)` is
//! `None`, even though the mathematical result (`0`) is in bounds.

pub fn i32_rem(x: i32, y: i32) -> i32 {
    x % y
}

pub fn i8_rem(x: i8, y: i8) -> i8 {
    x % y
}

pub fn i32_checked_rem(x: i32, y: i32) -> Option<i32> {
    x.checked_rem(y)
}

pub fn i64_checked_rem(x: i64, y: i64) -> Option<i64> {
    x.checked_rem(y)
}

/// The remainder has the sign of the dividend.
#[verify::test]
pub fn test_i32_rem() {
    assert!(i32_rem(7, 3) == 1);
    assert!(i32_rem(-7, 3) == -1);
    assert!(i32_rem(7, -3) == 1);
    assert!(i32_rem(-7, -3) == -1);
    assert!(i32_rem(i32::MIN, 1) == 0);
    assert!(i32_rem(i32::MIN + 1, -1) == 0);
    assert!(i32_rem(i32::MAX, -1) == 0);
}

#[verify::test]
pub fn test_i8_rem() {
    assert!(i8_rem(i8::MIN, 3) == -2);
    assert!(i8_rem(i8::MIN, i8::MAX) == -1);
}

/// `i32::checked_rem`: `None` on `0` and on `MIN, -1`.
#[verify::test]
pub fn test_i32_checked_rem() {
    assert!(matches!(i32_checked_rem(5, 2), Some(1)));
    assert!(matches!(i32_checked_rem(i32::MIN, 2), Some(0)));
    assert!(i32_checked_rem(5, 0).is_none());
    assert!(i32_checked_rem(i32::MIN, -1).is_none());
}

#[verify::test]
pub fn test_i64_checked_rem() {
    assert!(matches!(i64_checked_rem(i64::MIN, 1), Some(0)));
    assert!(i64_checked_rem(i64::MIN, -1).is_none());
}

#[cfg(test)]
mod tests {
    #[test]
    fn signed_rem() {
        super::test_i32_rem();
        super::test_i8_rem();
        super::test_i32_checked_rem();
        super::test_i64_checked_rem();
    }

    #[test]
    #[should_panic]
    fn i32_rem_min_neg_one() {
        let _ = super::i32_rem(std::hint::black_box(i32::MIN), std::hint::black_box(-1));
    }
}
