//@ [!lean] skip
//@ [lean] subdir=VecMethods
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of `Vec` methods (`Vec::is_empty`, `Vec::as_slice`,
//! `Vec::as_mut_slice`).
//!
//! `new_is_empty` and `pushed_is_empty` are the examples of the documentation of
//! `Vec::is_empty` (<https://doc.rust-lang.org/std/vec/struct.Vec.html#method.is_empty>).
//! The examples of `as_slice` and `as_mut_slice` use I/O, so we test them on
//! simple uses of the slice instead.

pub fn new_is_empty() -> bool {
    let v: Vec<i32> = Vec::new();
    v.is_empty()
}

#[verify::test]
pub fn test_new_is_empty() {
    assert!(new_is_empty());
}

pub fn pushed_is_empty() -> bool {
    let mut v = Vec::new();
    v.push(1);
    v.is_empty()
}

#[verify::test]
pub fn test_pushed_is_empty() {
    assert!(!pushed_is_empty());
}

/// `is_empty` guarding an index: the first element, or `default` for an empty vector.
pub fn first_or(v: &Vec<u32>, default: u32) -> u32 {
    if v.is_empty() {
        default
    } else {
        v[0]
    }
}

#[verify::test]
pub fn test_first_or() {
    let mut v = Vec::new();
    assert_eq!(first_or(&v, 7), 7);
    v.push(3);
    assert_eq!(first_or(&v, 7), 3);
}

/// `as_slice`: the slice has the elements of the vector.
pub fn as_slice_len(v: &Vec<u32>) -> usize {
    v.as_slice().len()
}

pub fn as_slice_first(v: &Vec<u32>) -> u32 {
    v.as_slice()[0]
}

#[verify::test]
pub fn test_as_slice() {
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    assert!(as_slice_len(&v) == 2);
    assert!(as_slice_first(&v) == 1);
}

/// `as_mut_slice`: a write through the slice updates the vector.
pub fn as_mut_slice_set_first(v: &mut Vec<u32>, x: u32) {
    v.as_mut_slice()[0] = x;
}

#[verify::test]
pub fn test_as_mut_slice() {
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    as_mut_slice_set_first(&mut v, 5);
    assert!(v[0] == 5);
    assert!(v[1] == 2);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vec_methods() {
        test_new_is_empty();
        test_pushed_is_empty();
        test_first_or();
        test_as_slice();
        test_as_mut_slice();
    }
}
