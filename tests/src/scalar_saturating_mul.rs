//@ [!lean] skip
//@ [lean] subdir=ScalarSaturatingMul
#![feature(register_tool)]
#![register_tool(verify)]
//! `saturating_mul`: the product, clamped to the bounds of the type.

pub fn i128_saturating_mul(x: i128, y: i128) -> i128 {
    x.saturating_mul(y)
}

pub fn i8_saturating_mul(x: i8, y: i8) -> i8 {
    x.saturating_mul(y)
}

pub fn u8_saturating_mul(x: u8, y: u8) -> u8 {
    x.saturating_mul(y)
}

#[verify::test]
pub fn test_saturating_mul() {
    assert!(i8_saturating_mul(100, -2) == i8::MIN);
    assert!(i8_saturating_mul(-100, -2) == i8::MAX);
    assert!(i8_saturating_mul(-128, -1) == i8::MAX);
    assert!(i8_saturating_mul(-5, 3) == -15);
    assert!(u8_saturating_mul(200, 2) == u8::MAX);
    assert!(u8_saturating_mul(20, 3) == 60);
    assert!(i128_saturating_mul(i128::MAX, 2) == i128::MAX);
    assert!(i128_saturating_mul(i128::MIN, 2) == i128::MIN);
    assert!(i128_saturating_mul(-3, 4) == -12);
}

#[cfg(test)]
mod tests {
    #[test]
    fn saturating_mul() {
        super::test_saturating_mul();
    }
}
