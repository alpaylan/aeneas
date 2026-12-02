//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! A loop which reassigns a `&mut` to a fresh borrow of the same place. The
//! loop fixed point is only reached at the third iteration.

pub fn reborrow_while(n: u32) -> u32 {
    let mut x = 0;
    let mut r = &mut x;
    let mut i = 0;
    while i < n {
        r = &mut x;
        i += 1;
    }
    x
}

pub fn reborrow_for(n: u32) -> u32 {
    let mut x = 1;
    let mut r = &mut x;
    for _ in 0..n {
        r = &mut x;
    }
    x
}

#[verify::test]
pub fn test_loop_reborrow_same_place() {
    assert!(reborrow_while(0) == 0);
    assert!(reborrow_while(3) == 0);
    assert!(reborrow_for(0) == 1);
    assert!(reborrow_for(3) == 1);
}
