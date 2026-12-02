//@ [lean,borrow-check] skip
//@ [coq,fstar] subdir=misc
#![feature(register_tool)]
#![register_tool(verify)]
//! `Vec::insert` in the F* and Coq models: it inserts (the length grows by
//! one) and does not overwrite, and inserting at the length appends (only
//! `i > len` panics). F* checks the `#[verify::test]` by normalization.

pub fn insert(mut v: Vec<u32>, i: usize, x: u32) -> Vec<u32> {
    v.insert(i, x);
    v
}

#[verify::test]
pub fn test_insert() {
    let mut v = Vec::new();
    v.push(1);
    v.push(3);
    let v = insert(v, 1, 2);
    assert!(v.len() == 3);
    let v = insert(v, 3, 4);
    assert!(v.len() == 4);
    let v = insert(v, 0, 0);
    assert!(v.len() == 5);
    let v = insert(Vec::new(), 0, 7);
    assert!(v.len() == 1);
}

#[cfg(test)]
mod tests {
    #[test]
    fn vec_insert() {
        super::test_insert();
    }

    #[test]
    #[should_panic]
    fn insert_past_len() {
        let _ = super::insert(Vec::new(), 1, 7);
    }
}
