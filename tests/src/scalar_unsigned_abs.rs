//@ [!lean] skip
//@ [lean] subdir=ScalarUnsignedAbs
#![feature(register_tool)]
#![register_tool(verify)]
//! `unsigned_abs` on the signed integers: it never overflows, even on `MIN`.

pub fn i32_unsigned_abs(x: i32) -> u32 {
    x.unsigned_abs()
}

pub fn i8_unsigned_abs(x: i8) -> u8 {
    x.unsigned_abs()
}

pub fn isize_unsigned_abs(x: isize) -> usize {
    x.unsigned_abs()
}

#[verify::test]
pub fn test_unsigned_abs() {
    assert!(i32_unsigned_abs(-5) == 5);
    assert!(i32_unsigned_abs(5) == 5);
    assert!(i32_unsigned_abs(i32::MIN) == 2147483648);
    assert!(i8_unsigned_abs(-128) == 128);
    assert!(i8_unsigned_abs(127) == 127);
    assert!(isize_unsigned_abs(-7) == 7);
}

#[cfg(test)]
mod tests {
    #[test]
    fn unsigned_abs() {
        super::test_unsigned_abs();
    }
}
