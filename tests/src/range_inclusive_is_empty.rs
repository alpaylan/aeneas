//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! `RangeInclusive::is_empty` has two `Idx: PartialOrd<Idx>` trait clauses in Charon (the one of
//! the impl and the one of the method), while its Lean model takes one instance.

pub fn is_empty(a: u8, b: u8) -> bool {
    (a..=b).is_empty()
}

pub fn is_empty_generic<T: PartialOrd>(a: T, b: T) -> bool {
    (a..=b).is_empty()
}

#[verify::test]
pub fn test_range_inclusive_is_empty() {
    assert!(!is_empty(0, 1));
    assert!(!is_empty(1, 1));
    assert!(is_empty(1, 0));
    assert!(is_empty_generic(3u32, 2u32));
    assert!(!is_empty_generic(2u32, 3u32));
}
