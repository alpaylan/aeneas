//@ [!lean] skip
//@ [lean] subdir=LoopMutArgReturned
#![feature(register_tool)]
#![register_tool(verify)]
//! A loop which writes through a `&mut` argument whose value is then
//! returned: the output of the loop is used twice, as the returned value and
//! as the value given back for the borrow.

pub fn incr_n_return(r: &mut u32, mut n: u32) -> u32 {
    while n > 0 {
        *r += 1;
        n -= 1;
    }
    *r
}

#[verify::test]
pub fn test_loop_mut_arg_returned() {
    let mut x = 7;
    let y = incr_n_return(&mut x, 3);
    assert!(y == 10);
    assert!(x == 10);
}

#[cfg(test)]
mod tests {
    #[test]
    fn loop_mut_arg_returned() {
        super::test_loop_mut_arg_returned();
    }
}
