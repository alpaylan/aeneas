//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! An array updated through an index (`buf[i] = x`), then read in a loop. The
//! temporary `&mut` of the update is still alive when we enter the loop, while
//! the loop body borrows the array immutably.

pub fn update_then_sum() -> u32 {
    let mut buf = [0u32; 4];
    buf[3] = 1;
    let mut i = 0;
    let mut s = 0;
    while i < 4 {
        s += buf[i];
        i += 1;
    }
    s
}

pub fn update_then_sum_mut(buf: &mut [u32; 4]) -> u32 {
    buf[3] = 1;
    let mut i = 0;
    let mut s = 0;
    while i < 4 {
        s += buf[i];
        i += 1;
    }
    s
}

pub fn push(v: &mut Vec<u8>, b: u8) -> Result<(), ()> {
    if v.len() >= 8 {
        return Err(());
    }
    v.push(b);
    Ok(())
}

/// The digits of `n` written in a buffer, then pushed with `?` (as in
/// `impl Display for usize`).
pub fn write_digits(mut n: u32, v: &mut Vec<u8>) -> Result<(), ()> {
    let mut buf = [0u8; 10];
    let mut cur = 10;
    loop {
        cur -= 1;
        buf[cur] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    while cur < 10 {
        push(v, buf[cur])?;
        cur += 1;
    }
    Ok(())
}

#[verify::test]
pub fn test_loop_after_array_update() {
    assert!(update_then_sum() == 1);
    let mut a = [2, 2, 2, 2];
    assert!(update_then_sum_mut(&mut a) == 7);
    assert!(a[3] == 1);
    let mut v = Vec::new();
    assert!(write_digits(1203, &mut v).is_ok());
    assert!(v.len() == 4);
    assert!(v[0] == b'1');
    assert!(v[3] == b'3');
    let mut w = Vec::new();
    assert!(!write_digits(123456789, &mut w).is_ok());
    assert!(w.len() == 8);
}
