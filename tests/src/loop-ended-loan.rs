//@ [!lean] skip
//! A loop entered while a region abstraction is still live in the state the abstraction of a
//! call returning a mutable borrow is left in once that borrow has been used and ended (an
//! ended mutable loan). This is the shape of `*a.get_mut(i).unwrap() = v` followed by a loop
//! (libm's `i!` macro in debug builds); the fixed-point matching must accept the ended loan.

fn unwrap_mut<'a>(o: Option<&'a mut u32>) -> &'a mut u32 {
    match o {
        Some(x) => x,
        None => panic!(),
    }
}

pub fn write_then_loop(y: &mut [u32], fq: &[u32; 20], n: usize) {
    *unwrap_mut(y.get_mut(0)) = 1;
    let mut acc = 0u32;
    for i in 1..=n {
        acc += fq[i];
    }
    y[1] = acc;
}

pub fn local_write_then_while(n: usize) -> u32 {
    let mut y = [0u32; 4];
    *unwrap_mut(y.get_mut(0)) = 1;
    let mut i = 0;
    while i < n {
        i += 1;
    }
    y[0]
}
