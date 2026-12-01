//@ [!lean] skip
//@ [lean] subdir=VerifyTestSplitFiles
//@ [lean] aeneas-args=-split-files
#![feature(register_tool)]
#![register_tool(verify)]
//! With `-split-files`, the `#guard` of a `#[verify::test]` must only be
//! emitted in `Funs.lean`, where the function is defined (and not in
//! `Types.lean`).

pub struct Pair {
    pub x: u32,
    pub y: u32,
}

pub fn sum(p: &Pair) -> u32 {
    p.x + p.y
}

#[verify::test]
pub fn test_sum() {
    assert!(sum(&Pair { x: 1, y: 2 }) == 3);
}

#[cfg(test)]
mod tests {
    #[test]
    fn sum() {
        super::test_sum();
    }
}
