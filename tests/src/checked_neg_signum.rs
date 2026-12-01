//@ [!lean] skip
//@ [lean] subdir=CheckedNegSignum
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for `checked_neg` (signed and unsigned) and `<iN>::signum`, on the
//! examples of the Rust documentation.

pub fn i32_checked_neg(x: i32) -> Option<i32> {
    x.checked_neg()
}

pub fn u32_checked_neg(x: u32) -> Option<u32> {
    x.checked_neg()
}

pub fn i32_signum(x: i32) -> i32 {
    x.signum()
}

pub fn i8_signum(x: i8) -> i8 {
    x.signum()
}

/// `i32::checked_neg`: `5.checked_neg() == Some(-5)`, `MIN.checked_neg() == None`.
#[verify::test]
pub fn test_i32_checked_neg() {
    assert!(matches!(i32_checked_neg(5), Some(-5)));
    assert!(matches!(i32_checked_neg(-5), Some(5)));
    assert!(matches!(i32_checked_neg(i32::MAX), Some(-2147483647)));
    assert!(i32_checked_neg(i32::MIN).is_none());
}

/// `u32::checked_neg`: `0.checked_neg() == Some(0)`, `1.checked_neg() == None`.
#[verify::test]
pub fn test_u32_checked_neg() {
    assert!(matches!(u32_checked_neg(0), Some(0)));
    assert!(u32_checked_neg(1).is_none());
    assert!(u32_checked_neg(u32::MAX).is_none());
}

/// `i32::signum`: `10.signum() == 1`, `0.signum() == 0`, `(-10).signum() == -1`.
#[verify::test]
pub fn test_i32_signum() {
    assert!(i32_signum(10) == 1);
    assert!(i32_signum(0) == 0);
    assert!(i32_signum(-10) == -1);
    assert!(i32_signum(i32::MIN) == -1);
    assert!(i32_signum(i32::MAX) == 1);
}

/// `i8::signum` on the extremes.
#[verify::test]
pub fn test_i8_signum() {
    assert!(i8_signum(i8::MIN) == -1);
    assert!(i8_signum(i8::MAX) == 1);
}

#[cfg(test)]
mod tests {
    #[test]
    fn checked_neg_signum() {
        super::test_i32_checked_neg();
        super::test_u32_checked_neg();
        super::test_i32_signum();
        super::test_i8_signum();
    }
}
