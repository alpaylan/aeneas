//@ [!lean] skip
//@ [lean] subdir=ScalarCheckedRemEuclid
#![feature(register_tool)]
#![register_tool(verify)]
//! `checked_rem_euclid`: `None` on a zero divisor, and on the signed
//! integers on `MIN, -1`; otherwise the least nonnegative remainder.

pub fn i32_checked_rem_euclid(x: i32, y: i32) -> Option<i32> {
    x.checked_rem_euclid(y)
}

pub fn i8_checked_rem_euclid(x: i8, y: i8) -> Option<i8> {
    x.checked_rem_euclid(y)
}

pub fn u64_checked_rem_euclid(x: u64, y: u64) -> Option<u64> {
    x.checked_rem_euclid(y)
}

#[verify::test]
pub fn test_checked_rem_euclid() {
    assert!(i32_checked_rem_euclid(7, 2).unwrap() == 1);
    assert!(i32_checked_rem_euclid(-7, 2).unwrap() == 1);
    assert!(i32_checked_rem_euclid(-7, -2).unwrap() == 1);
    assert!(i32_checked_rem_euclid(5, 0).is_none());
    assert!(i32_checked_rem_euclid(i32::MIN, -1).is_none());
    assert!(i32_checked_rem_euclid(i32::MIN, 1).unwrap() == 0);
    assert!(i8_checked_rem_euclid(-128, -1).is_none());
    assert!(i8_checked_rem_euclid(-128, 3).unwrap() == 1);
    assert!(u64_checked_rem_euclid(17, 5).unwrap() == 2);
    assert!(u64_checked_rem_euclid(17, 0).is_none());
}

#[cfg(test)]
mod tests {
    #[test]
    fn checked_rem_euclid() {
        super::test_checked_rem_euclid();
    }
}
