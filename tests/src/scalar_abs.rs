//@ [!lean] skip
//@ [lean] subdir=ScalarAbs
#![feature(register_tool)]
#![register_tool(verify)]
//! `abs` on the signed integers (`MIN.abs()` overflows).

pub fn i32_abs(x: i32) -> i32 {
    x.abs()
}

pub fn i128_abs(x: i128) -> i128 {
    x.abs()
}

pub fn i8_abs(x: i8) -> i8 {
    x.abs()
}

#[verify::test]
pub fn test_abs() {
    assert!(i32_abs(-5) == 5);
    assert!(i32_abs(5) == 5);
    assert!(i32_abs(0) == 0);
    assert!(i32_abs(-i32::MAX) == i32::MAX);
    assert!(i128_abs(-170141183460469231731687303715884105727) == i128::MAX);
    assert!(i128_abs(-3) == 3);
    assert!(i8_abs(-128 + 1) == 127);
}

#[cfg(test)]
mod tests {
    #[test]
    fn abs() {
        super::test_abs();
    }
}
