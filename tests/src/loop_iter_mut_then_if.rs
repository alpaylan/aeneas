//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! A `for` loop over mutable borrows (`iter_mut()`, `&mut array`) followed by an `if` or a
//! `match`. When the context is simplified before the join after the `if`, the loan projector of
//! the loop abstraction over the dead iterator is ended and removed from the abstraction: its
//! backward function must still be applied to the final iterator.

pub fn slice_then_if(s: &mut [u8], b: bool) -> u8 {
    let mut n = 0;
    for x in s.iter_mut() {
        *x = 1;
        n = 2;
    }
    if b {
        n = 3;
    }
    s[0] + n
}

pub fn array_then_if(p: u8) -> u8 {
    let mut a = [p, 1];
    let mut s = 0;
    for x in &mut a {
        *x = 2;
        s += 1;
    }
    if p == 0 {
        s = 10;
    }
    a[0] + s
}

pub fn array_then_match(p: u8) -> u8 {
    let mut a = [p, 1];
    let mut s = 0;
    for x in a.iter_mut() {
        *x = (*x).max(3);
        s = s ^ *x;
    }
    let t = match p {
        0 => s,
        1..=2 => 7,
        _ => 9,
    };
    a[0] + a[1] + t
}

#[verify::test]
pub fn test_loop_iter_mut_then_if() {
    let mut v = [5, 6];
    assert!(slice_then_if(&mut v, true) == 4);
    assert!(v[0] == 1 && v[1] == 1);
    let mut w = [5, 6];
    assert!(slice_then_if(&mut w, false) == 3);
    assert!(array_then_if(0) == 12);
    assert!(array_then_if(3) == 4);
    assert!(array_then_match(0) == 6);
    assert!(array_then_match(2) == 13);
    assert!(array_then_match(5) == 17);
}
