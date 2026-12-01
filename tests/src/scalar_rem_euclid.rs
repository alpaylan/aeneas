//@ [!lean] skip
//@ [lean] subdir=ScalarRemEuclid
#![feature(register_tool)]
#![register_tool(verify)]
//! `rem_euclid`: the least nonnegative remainder. It panics on a zero
//! divisor, and on the signed integers on `MIN, -1`.

pub fn i32_rem_euclid(x: i32, y: i32) -> i32 {
    x.rem_euclid(y)
}

pub fn i128_rem_euclid(x: i128, y: i128) -> i128 {
    x.rem_euclid(y)
}

pub fn u64_rem_euclid(x: u64, y: u64) -> u64 {
    x.rem_euclid(y)
}

#[verify::test]
pub fn test_rem_euclid() {
    assert!(i32_rem_euclid(7, 2) == 1);
    assert!(i32_rem_euclid(-7, 2) == 1);
    assert!(i32_rem_euclid(7, -2) == 1);
    assert!(i32_rem_euclid(-7, -2) == 1);
    assert!(i32_rem_euclid(-6, 3) == 0);
    assert!(i32_rem_euclid(i32::MIN, 1) == 0);
    assert!(i128_rem_euclid(i128::MIN, 3) == 1);
    assert!(i128_rem_euclid(-1, i128::MAX) == i128::MAX - 1);
    assert!(u64_rem_euclid(17, 5) == 2);
}

#[cfg(test)]
mod tests {
    #[test]
    fn rem_euclid() {
        super::test_rem_euclid();
    }
}
