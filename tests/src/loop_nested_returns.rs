//@ [!lean] skip
//@ [lean] subdir=LoopNestedReturns
#![feature(register_tool)]
#![register_tool(verify)]
//! Returns from nested loops (`PrePasses.restore_returns`, `PrePasses.eliminate_outer_jumps`
//! and `PrePasses.update_loops`): from the inner loop, from the outer loop after the inner one,
//! from three loops, from sequences of loops, next to `break`s and `continue`s of both loops
//! (labeled or not), with a returned value which is not `Copy`, and while a mutable borrow is
//! live.
//!
//! Each function is checked on every input of a small domain against the table of its values,
//! which rustc computed: in Lean by the `#guard` of the `#[verify::test]` functions below, and
//! natively by `cargo test`.

/// A returned value which is not `Copy`.
pub struct Pair {
    pub i: u32,
    pub j: u32,
}

/// Return from the inner loop: the first `(i, j)`, in the order of the loops, with `i < n`,
/// `j < m` and `i + j == t`.
pub fn find_pair(n: u32, m: u32, t: u32) -> Option<Pair> {
    let mut i = 0;
    while i < n {
        let mut j = 0;
        while j < m {
            if i + j == t {
                return Some(Pair { i, j });
            }
            j += 1;
        }
        i += 1;
    }
    None
}

/// Return from the outer loop after the inner one; the nest is followed by a loop.
pub fn ret_outer_after_inner(n: u32, m: u32, t: u32) -> u32 {
    let mut i = 0;
    while i < n {
        let mut s = 0;
        let mut j = 0;
        while j < m {
            s += i + j;
            j += 1;
        }
        if s == t {
            return 10 * i + s;
        }
        i += 1;
    }
    let mut k = 0;
    while k < t {
        if k * k == t {
            return 200 + k;
        }
        k += 1;
    }
    100
}

/// Breaks and continues in both loops, and returns from both.
pub fn mixed(n: u32, m: u32, a: u32, b: u32) -> u32 {
    let mut acc = 0;
    let mut i = 0;
    while i < n {
        i += 1;
        if i == a {
            continue;
        }
        let mut j = 0;
        while j < m {
            j += 1;
            if j == b {
                continue;
            }
            if i + j == a + b {
                break;
            }
            acc += i * j;
            if acc >= 6 + a {
                return 1000 + acc;
            }
        }
        if acc == 2 * b + 1 {
            return 500 + i;
        }
        if i == b + 2 {
            break;
        }
    }
    acc
}

/// Jumps to the outer loop from the inner one (`continue 'outer`, `break 'outer`) and a return.
pub fn labeled(n: u32, m: u32, a: u32) -> u32 {
    let mut acc = 0;
    let mut i = 0;
    'outer: while i < n {
        i += 1;
        let mut j = 0;
        while j < m {
            j += 1;
            if j == a {
                continue 'outer;
            }
            if i * j == a + 3 {
                break 'outer;
            }
            acc += j;
            if acc > 2 * a + 4 {
                return 100 + acc;
            }
        }
        acc += 10;
    }
    acc
}

/// A return from three nested loops.
pub fn ret_depth3(n: u32, t: u32) -> u32 {
    let mut i = 0;
    while i < n {
        let mut j = 0;
        while j < n {
            let mut k = 0;
            while k < n {
                if i + 2 * j + 3 * k == t {
                    return 100 * i + 10 * j + k;
                }
                k += 1;
            }
            j += 1;
        }
        i += 1;
    }
    1000
}

/// Sequential loops which return (the continuation of each loop but the last contains loops).
pub fn sequential(n: u32, a: u32, b: u32) -> u32 {
    let mut i = 0;
    while i < n {
        if i == a {
            return 10 + i;
        }
        i += 1;
    }
    let mut j = 0;
    while j < n {
        if j * 2 == b {
            return 20 + j;
        }
        j += 1;
    }
    let mut k = 0;
    while k < n {
        if k + a == b + 1 {
            return 30 + k;
        }
        k += 1;
    }
    0
}

/// A loop which returns in a branch, followed by statements after the branch.
pub fn ret_in_branch(c: bool, n: u32, t: u32) -> u32 {
    let mut r = 1;
    if c {
        let mut i = 0;
        while i < n {
            if i * i == t {
                return 50 + i;
            }
            i += 1;
        }
        r = 2;
    }
    r + n
}

/// An inner loop which only exits by returning (or panicking).
pub fn ret_inner_no_break(n: u32, t: u32) -> u32 {
    let mut acc = 0;
    let mut i = 0;
    while i < n {
        if i * 3 > t {
            let mut j = i;
            loop {
                if j * j >= t + acc {
                    return 10 * j + i;
                }
                j += 1;
            }
        }
        acc += i;
        i += 1;
    }
    acc
}

/// An inner loop which exits by a `continue 'outer` or by returning only.
pub fn continue_or_return(n: u32, t: u32) -> u32 {
    let mut acc = 0;
    let mut i = 0;
    'outer: while i < n {
        i += 1;
        let mut j = 0;
        loop {
            j += 1;
            if j > i {
                continue 'outer;
            }
            acc += j;
            if acc == t {
                return 100 * i + j;
            }
        }
    }
    acc
}

/// Return from the inner loop while a mutable borrow is live: the first `(i, k)` with
/// `a[i] + k == t`, after incrementing `a[i]`.
pub fn find_and_bump(a: &mut [u32; 4], t: u32) -> u32 {
    let mut i = 0;
    while i < 4 {
        let mut k = 0;
        while k < 3 {
            if a[i] + k == t {
                a[i] += 1;
                return 10 * i as u32 + k;
            }
            k += 1;
        }
        i += 1;
    }
    100
}

// The values of the functions on their domain, computed by rustc (in the order of the loops of
// the tests below).
const FIND_PAIR: [u32; 128] = [
    100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
    100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
    100, 100, 0, 100, 100, 100, 100, 100, 100, 100, 0, 1, 100, 100, 100, 100, 100, 100, 0, 1, 2,
    100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 0, 10, 100, 100, 100, 100,
    100, 100, 0, 1, 11, 100, 100, 100, 100, 100, 0, 1, 2, 12, 100, 100, 100, 100, 100, 100, 100,
    100, 100, 100, 100, 100, 0, 10, 20, 100, 100, 100, 100, 100, 0, 1, 11, 21, 100, 100, 100, 100,
    0, 1, 2, 12, 22, 100, 100, 100,
];
const RET_OUTER_AFTER_INNER: [u32; 160] = [
    100, 100, 100, 100, 202, 100, 100, 100, 100, 203, 100, 100, 100, 100, 202, 100, 100, 100, 100,
    203, 100, 100, 100, 100, 202, 100, 100, 100, 100, 203, 100, 100, 100, 100, 202, 100, 100, 100,
    100, 203, 0, 100, 100, 100, 202, 100, 100, 100, 100, 203, 0, 100, 100, 100, 202, 100, 100, 100,
    100, 203, 100, 1, 100, 100, 202, 100, 100, 100, 100, 203, 100, 100, 100, 3, 202, 100, 100, 100,
    100, 203, 0, 100, 100, 100, 202, 100, 100, 100, 100, 203, 0, 11, 100, 100, 202, 100, 100, 100,
    100, 203, 100, 1, 100, 13, 202, 100, 100, 100, 100, 203, 100, 100, 100, 3, 202, 100, 16, 100,
    100, 203, 0, 100, 100, 100, 202, 100, 100, 100, 100, 203, 0, 11, 22, 100, 202, 100, 100, 100,
    100, 203, 100, 1, 100, 13, 202, 25, 100, 100, 100, 203, 100, 100, 100, 3, 202, 100, 16, 100,
    100, 29,
];
const MIXED: [u32; 400] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    501, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 501, 0, 1, 1, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 501, 2,
    1, 3, 1006, 5, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 501, 2, 4, 3, 1006, 1009, 0, 1, 0, 0, 0, 0, 0, 0,
    1, 3, 501, 2, 4, 501, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 501, 0, 2, 1, 2, 0, 0, 2,
    0, 0, 1, 1, 501, 0, 3, 3, 1009, 1006, 2, 1, 6, 4, 0, 2, 0, 0, 1, 3, 501, 2, 3, 1009, 1006,
    1009, 1008, 1, 1012, 1010, 0, 2, 0, 0, 1, 3, 501, 2, 6, 1009, 1006, 1009, 1008, 1, 1012, 1010,
    0, 2, 0, 0, 1, 3, 501, 2, 6, 501, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 501, 0, 503,
    4, 2, 0, 3, 2, 3, 0, 1, 4, 501, 0, 3, 3, 1009, 1006, 503, 1010, 6, 1010, 3, 2, 1009, 6, 1, 6,
    501, 2, 3, 1009, 1006, 1009, 1008, 1010, 1012, 1010, 1012, 2, 1009, 1015, 1, 6, 501, 2, 6,
    1009, 1006, 1009, 1008, 1010, 1012, 1010, 1012, 2, 1009, 1015, 1, 6, 501, 2, 6, 501, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 501, 0, 503, 1008, 2, 0, 1007, 6, 7, 0, 504, 4, 501, 0,
    3, 504, 1009, 1006, 503, 1010, 6, 1010, 1007, 1014, 1009, 6, 504, 6, 501, 1010, 3, 1009, 1006,
    1009, 1008, 1010, 1012, 1010, 1012, 1014, 1009, 1015, 1017, 6, 501, 1010, 6, 1009, 1006, 1009,
    1008, 1010, 1012, 1010, 1012, 1014, 1009, 1015, 1017, 6, 501, 1010, 6, 501,
];
const LABELED: [u32; 150] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10,
    10, 10, 10, 10, 10, 11, 0, 11, 11, 11, 11, 13, 0, 1, 13, 13, 13, 3, 0, 1, 3, 16, 16, 3, 0, 1,
    3, 6, 20, 20, 20, 20, 20, 20, 20, 112, 0, 112, 112, 22, 22, 114, 0, 2, 114, 114, 116, 3, 0, 2,
    6, 117, 117, 3, 0, 2, 6, 12, 121, 30, 30, 30, 30, 30, 30, 112, 0, 112, 112, 123, 123, 114, 0,
    3, 114, 114, 116, 3, 0, 3, 7, 117, 117, 3, 0, 3, 7, 113, 121, 40, 40, 40, 40, 40, 40, 112, 0,
    112, 112, 123, 123, 114, 0, 4, 114, 114, 116, 3, 0, 4, 7, 117, 117, 3, 0, 4, 7, 113, 121,
];
const RET_DEPTH3: [u32; 64] = [
    1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000,
    0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 0,
    100, 10, 1, 101, 11, 111, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 0, 100, 10, 1,
    20, 11, 2, 21, 12, 112, 22, 122, 222, 1000, 1000, 1000,
];
const SEQUENTIAL: [u32; 120] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10,
    10, 10, 10, 10, 10, 20, 0, 0, 0, 0, 0, 20, 30, 0, 0, 0, 0, 20, 0, 30, 0, 0, 0, 20, 0, 0, 30, 0,
    0, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 20, 30, 21, 0, 0, 0, 20, 0, 21, 31, 0, 0,
    20, 0, 21, 30, 31, 0, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12,
    20, 0, 21, 31, 22, 0, 20, 0, 21, 30, 22, 32,
];
const RET_IN_BRANCH: [u32; 100] = [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 50, 3, 3,
    3, 3, 3, 3, 3, 3, 3, 50, 51, 4, 4, 4, 4, 4, 4, 4, 4, 50, 51, 5, 5, 52, 5, 5, 5, 5, 5, 50, 51,
    6, 6, 52, 6, 6, 6, 6, 53,
];
const RET_INNER_NO_BREAK: [u32; 50] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 21, 1, 1, 1, 1, 1, 1, 1,
    11, 11, 21, 22, 32, 32, 3, 3, 3, 3, 11, 11, 21, 22, 32, 32, 33, 43, 43, 6,
];
const CONTINUE_OR_RETURN: [u32; 80] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 101, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 4, 101, 201, 4, 202, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 10, 101, 201, 10, 202, 301, 10, 302,
    10, 10, 303, 10, 10, 10, 10, 10, 20, 101, 201, 20, 202, 301, 20, 302, 20, 20, 303, 401, 20,
    402, 20, 20,
];
const FIND_AND_BUMP: [u32; 40] = [
    1201, 11201, 21201, 110301, 120301, 1000201, 1000201, 1000201, 1000201, 1000201, 1001312, 2312,
    12312, 22312, 111412, 121412, 1001312, 1001312, 1001312, 1001312, 1002423, 1002423, 3423,
    13423, 23423, 112523, 122523, 1002423, 1002423, 1002423, 1003534, 1003534, 1003534, 4534,
    14534, 24534, 113634, 123634, 1003534, 1003534,
];

/// `find_pair` on its domain: `n, m < 4`, `t < 8`; `Some(p)` is `10 * p.i + p.j`, `None` is `100`.
#[verify::test]
pub fn test_find_pair() {
    let mut i = 0;
    let mut n = 0;
    while n < 4 {
        let mut m = 0;
        while m < 4 {
            let mut t = 0;
            while t < 8 {
                let v = match find_pair(n, m, t) {
                    Some(p) => 10 * p.i + p.j,
                    None => 100,
                };
                assert!(v == FIND_PAIR[i]);
                i += 1;
                t += 1;
            }
            m += 1;
        }
        n += 1;
    }
}

/// `ret_outer_after_inner` on its domain: `n, m < 4`, `t < 10`.
#[verify::test]
pub fn test_ret_outer_after_inner() {
    let mut i = 0;
    let mut n = 0;
    while n < 4 {
        let mut m = 0;
        while m < 4 {
            let mut t = 0;
            while t < 10 {
                let v = ret_outer_after_inner(n, m, t);
                assert!(v == RET_OUTER_AFTER_INNER[i]);
                i += 1;
                t += 1;
            }
            m += 1;
        }
        n += 1;
    }
}

/// `mixed` on its domain: `n, m < 5`, `a, b < 4`.
#[verify::test]
pub fn test_mixed() {
    let mut i = 0;
    let mut n = 0;
    while n < 5 {
        let mut m = 0;
        while m < 5 {
            let mut a = 0;
            while a < 4 {
                let mut b = 0;
                while b < 4 {
                    let v = mixed(n, m, a, b);
                    assert!(v == MIXED[i]);
                    i += 1;
                    b += 1;
                }
                a += 1;
            }
            m += 1;
        }
        n += 1;
    }
}

/// `labeled` on its domain: `n, m < 5`, `a < 6`.
#[verify::test]
pub fn test_labeled() {
    let mut i = 0;
    let mut n = 0;
    while n < 5 {
        let mut m = 0;
        while m < 5 {
            let mut a = 0;
            while a < 6 {
                let v = labeled(n, m, a);
                assert!(v == LABELED[i]);
                i += 1;
                a += 1;
            }
            m += 1;
        }
        n += 1;
    }
}

/// `ret_depth3` on its domain: `n < 4`, `t < 16`.
#[verify::test]
pub fn test_ret_depth3() {
    let mut i = 0;
    let mut n = 0;
    while n < 4 {
        let mut t = 0;
        while t < 16 {
            let v = ret_depth3(n, t);
            assert!(v == RET_DEPTH3[i]);
            i += 1;
            t += 1;
        }
        n += 1;
    }
}

/// `sequential` on its domain: `n < 4`, `a < 5`, `b < 6`.
#[verify::test]
pub fn test_sequential() {
    let mut i = 0;
    let mut n = 0;
    while n < 4 {
        let mut a = 0;
        while a < 5 {
            let mut b = 0;
            while b < 6 {
                let v = sequential(n, a, b);
                assert!(v == SEQUENTIAL[i]);
                i += 1;
                b += 1;
            }
            a += 1;
        }
        n += 1;
    }
}

/// `ret_in_branch` on its domain: `c` (`false`, then `true`), `n < 5`, `t < 10`.
#[verify::test]
pub fn test_ret_in_branch() {
    let mut i = 0;
    let mut c = 0;
    while c < 2 {
        let mut n = 0;
        while n < 5 {
            let mut t = 0;
            while t < 10 {
                let v = ret_in_branch(c == 1, n, t);
                assert!(v == RET_IN_BRANCH[i]);
                i += 1;
                t += 1;
            }
            n += 1;
        }
        c += 1;
    }
}

/// `ret_inner_no_break` on its domain: `n < 5`, `t < 10`.
#[verify::test]
pub fn test_ret_inner_no_break() {
    let mut i = 0;
    let mut n = 0;
    while n < 5 {
        let mut t = 0;
        while t < 10 {
            let v = ret_inner_no_break(n, t);
            assert!(v == RET_INNER_NO_BREAK[i]);
            i += 1;
            t += 1;
        }
        n += 1;
    }
}

/// `continue_or_return` on its domain: `n < 5`, `t < 16`.
#[verify::test]
pub fn test_continue_or_return() {
    let mut i = 0;
    let mut n = 0;
    while n < 5 {
        let mut t = 0;
        while t < 16 {
            let v = continue_or_return(n, t);
            assert!(v == CONTINUE_OR_RETURN[i]);
            i += 1;
            t += 1;
        }
        n += 1;
    }
}

/// `find_and_bump` on its domain: `a = [x, x + 2, x, x + 1]` with `x < 4`, `t < 10`; the value is the returned value, then the
/// digits of `a` after the call.
#[verify::test]
pub fn test_find_and_bump() {
    let mut i = 0;
    let mut x = 0;
    while x < 4 {
        let mut t = 0;
        while t < 10 {
            let mut a = [x, x + 2, x, x + 1];
            let r = find_and_bump(&mut a, t);
            let v = r * 10000 + a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3];
            assert!(v == FIND_AND_BUMP[i]);
            i += 1;
            t += 1;
        }
        x += 1;
    }
}

#[cfg(test)]
mod tests {
    /// The tables are rustc's values.
    #[test]
    fn tables() {
        super::test_find_pair();
        super::test_ret_outer_after_inner();
        super::test_mixed();
        super::test_labeled();
        super::test_ret_depth3();
        super::test_sequential();
        super::test_ret_in_branch();
        super::test_ret_inner_no_break();
        super::test_continue_or_return();
        super::test_find_and_bump();
    }
}
