//@ [!lean] skip
//@ [lean] subdir=ScalarAbsVariants
#![feature(register_tool)]
#![register_tool(verify)]
//! `checked_abs`, `wrapping_abs` and `saturating_abs` on the signed
//! integers: they differ on `MIN` (`None`, `MIN`, `MAX`).

pub fn i32_checked_abs(x: i32) -> Option<i32> {
    x.checked_abs()
}

pub fn i32_wrapping_abs(x: i32) -> i32 {
    x.wrapping_abs()
}

pub fn i32_saturating_abs(x: i32) -> i32 {
    x.saturating_abs()
}

pub fn i8_wrapping_abs(x: i8) -> i8 {
    x.wrapping_abs()
}

pub fn i128_saturating_abs(x: i128) -> i128 {
    x.saturating_abs()
}

#[verify::test]
pub fn test_abs_variants() {
    assert!(i32_checked_abs(-5).unwrap() == 5);
    assert!(i32_checked_abs(i32::MIN).is_none());
    assert!(i32_wrapping_abs(-5) == 5);
    assert!(i32_wrapping_abs(i32::MIN) == i32::MIN);
    assert!(i32_saturating_abs(-5) == 5);
    assert!(i32_saturating_abs(i32::MIN) == i32::MAX);
    assert!(i8_wrapping_abs(-128) == -128);
    assert!(i8_wrapping_abs(-127) == 127);
    assert!(i128_saturating_abs(i128::MIN) == i128::MAX);
    assert!(i128_saturating_abs(-3) == 3);
}

#[cfg(test)]
mod tests {
    #[test]
    fn abs_variants() {
        super::test_abs_variants();
    }
}
