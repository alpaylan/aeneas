//@ [!lean] skip
//@ [lean] subdir=LoopBodyAlwaysBreaks
#![feature(register_tool)]
#![register_tool(verify)]
//! A loop nested in a loop whose body always breaks: the outer loop doesn't
//! get an auxiliary function for its body, but the inner loop does.

pub fn nested_while_in_breaking_loop(mut v: u32) -> u32 {
    loop {
        let mut j: u32 = 0;
        while j < 4 {
            v += 1;
            j += 1;
        }
        if true {
            break;
        }
    }
    v
}

pub fn nested_for_in_breaking_loop(mut v: u32, n: u32) -> u32 {
    loop {
        for _ in 0..n {
            v += 2;
        }
        if v > 0 || true {
            break;
        }
    }
    v
}

#[verify::test]
pub fn test_loop_body_always_breaks() {
    assert!(nested_while_in_breaking_loop(0) == 4);
    assert!(nested_while_in_breaking_loop(3) == 7);
    assert!(nested_for_in_breaking_loop(1, 3) == 7);
}

#[cfg(test)]
mod tests {
    #[test]
    fn loop_body_always_breaks() {
        super::test_loop_body_always_breaks();
    }
}
