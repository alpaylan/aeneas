//@ [!lean] skip
//@ [lean] aeneas-args=-loops-to-rec
#![feature(register_tool)]
#![register_tool(verify)]
//! The `-loops-to-rec` version of `loop_body_two_matches.rs`: a loop with two `match` over the
//! same variable, the second one with one more literal arm. Lean can't generate the equational
//! theorems of the recursive loop definition: the `rust_loop` attribute must not fail on it.

pub fn two_matches(x: u32) -> u32 {
    let mut s = 0;
    while s < 1 {
        s += match x {
            5 => 1,
            _ => 2,
        };
        s += match x {
            5 => 3,
            6 => 4,
            _ => 5,
        };
    }
    s
}

#[verify::test]
pub fn test_two_matches() {
    assert!(two_matches(5) == 4);
    assert!(two_matches(6) == 6);
    assert!(two_matches(7) == 7);
}
