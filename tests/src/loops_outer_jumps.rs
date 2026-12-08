//@ [!lean] skip
//@ [lean] subdir=LoopsOuterJumps
#![feature(register_tool)]
#![register_tool(verify)]
//! Jumps out of more than the innermost loop: `break 'outer` and `continue 'outer`
//! (`core::str::pattern::TwoWaySearcher::next` and
//! `core::slice::ascii::is_ascii` have such loops). They are rewritten into breaks of the
//! innermost loop followed by a dispatch on an exit code (`PrePasses.eliminate_outer_jumps`).
//! The tests below check the values on several inputs, so that a wrong dispatch is caught.

/// `break 'outer`: the first pair `(i, j)`, `j < i < n`, with `i * j >= k`.
pub fn break_outer(n: u32, k: u32) -> u32 {
    let mut res = 0;
    let mut i = 0;
    'outer: while i < n {
        let mut j = 0;
        while j < i {
            if i * j >= k {
                res = i * 100 + j;
                break 'outer;
            }
            j += 1;
        }
        i += 1;
    }
    res
}

/// `continue 'outer`: count the rows that contain no multiple of `m` (other than `0`).
pub fn continue_outer(n: u32, m: u32) -> u32 {
    let mut count = 0;
    let mut i = 0;
    'outer: while i < n {
        i += 1;
        let mut j = 1;
        while j <= i {
            if (i * j) % m == 0 {
                continue 'outer;
            }
            j += 1;
        }
        count += 1;
    }
    count
}

/// Three levels: a `break` of the outermost loop and a `continue` of the middle one from the
/// innermost loop, next to plain `break`s.
pub fn three_levels(n: u32) -> u32 {
    let mut acc = 0;
    let mut a = 0;
    'a: loop {
        if a >= n {
            break;
        }
        a += 1;
        let mut b = 0;
        'b: while b < n {
            b += 1;
            let mut c = 0;
            loop {
                c += 1;
                if c > b {
                    break;
                }
                if a + b + c == 7 {
                    continue 'b;
                }
                if a * b * c == 12 {
                    break 'a;
                }
                acc += 1;
            }
            acc += 100;
        }
    }
    acc + a * 10000
}

#[verify::test]
pub fn test_loops_outer_jumps() {
    // The expected values are rustc's.
    assert!(break_outer(10, 0) == 100);
    assert!(break_outer(10, 12) == 403);
    assert!(break_outer(3, 100) == 0);
    assert!(continue_outer(6, 4) == 2);
    assert!(continue_outer(0, 4) == 0);
    assert!(continue_outer(10, 3) == 2);
    assert!(three_levels(0) == 0);
    assert!(three_levels(1) == 10101);
    assert!(three_levels(2) == 20406);
    assert!(three_levels(3) == 30511);
    assert!(three_levels(4) == 30512);
    assert!(three_levels(6) == 10207);
}

#[cfg(test)]
mod tests {
    #[test]
    fn loops_outer_jumps() {
        super::test_loops_outer_jumps();
    }
}
