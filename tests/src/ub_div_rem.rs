//@ [!lean] skip
//@ [lean] subdir=UbDivRem
#![feature(register_tool)]
#![register_tool(verify)]
//! A division or remainder whose result is written to a `Vec` index: the
//! check of the divisor is separated from the operation by the call to
//! `index_mut`, so Charon emits the operation in its `UB` mode (`ub.%`,
//! `ub./`). The Lean extraction must use the same notation as for the
//! `Panic` mode.

pub fn rem_into_vec(w: &mut Vec<u8>, p: u8) {
    w[0] = p % 5;
}

pub fn div_into_vec(w: &mut Vec<u8>, p: u8) {
    w[0] = p / 5;
}

pub fn rem_into_vec_signed(w: &mut Vec<i32>, p: i32, q: i32) {
    w[1] = p % q;
}

pub fn div_into_vec_signed(w: &mut Vec<i32>, p: i32, q: i32) {
    w[1] = p / q;
}

#[verify::test]
pub fn test_ub_div_rem() {
    let mut w = Vec::new();
    w.push(7);
    rem_into_vec(&mut w, 13);
    assert!(w[0] == 3);
    div_into_vec(&mut w, 13);
    assert!(w[0] == 2);
    let mut v = Vec::new();
    v.push(0);
    v.push(0);
    rem_into_vec_signed(&mut v, -7, 2);
    assert!(v[1] == -1);
    div_into_vec_signed(&mut v, -7, 2);
    assert!(v[1] == -3);
}

#[cfg(test)]
mod tests {
    #[test]
    fn ub_div_rem() {
        super::test_ub_div_rem();
    }
}
