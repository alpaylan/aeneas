//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! Loops which re-point a `&mut`: after filtering the useless loop outputs,
//! only one output remains, and it has a tuple type.

pub fn reborrow_field(p: &mut (u8, u8), mut n: u32) {
    let mut x = 0;
    let mut r = &mut p.0;
    while n > 0 {
        r = &mut x;
        n -= 1;
    }
    *r = 1;
}

pub fn reborrow_local(a: u8, mut n: u32) -> u8 {
    let mut x = a;
    let mut y = 0;
    let mut r = &mut x;
    while n > 0 {
        r = &mut y;
        n -= 1;
    }
    a + y
}

#[verify::test]
pub fn test_loop_reborrow_tuple_output() {
    let mut p = (5, 7);
    reborrow_field(&mut p, 0);
    assert!(p.0 == 1 && p.1 == 7);
    let mut p = (5, 7);
    reborrow_field(&mut p, 2);
    assert!(p.0 == 5 && p.1 == 7);
    assert!(reborrow_local(5, 3) == 5);
}
