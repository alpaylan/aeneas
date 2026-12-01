//@ [!lean] skip
//@ [lean] subdir=VecInsert
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for `Vec::insert`: it panics only if the index is greater than the
//! length, and inserting at the length appends.

pub fn insert(mut v: Vec<u32>, i: usize, x: u32) -> Vec<u32> {
    v.insert(i, x);
    v
}

pub fn insert_at_len(mut v: Vec<u32>, x: u32) -> Vec<u32> {
    let n = v.len();
    v.insert(n, x);
    v
}

/// Inserting at the length (here, into an empty vector) appends.
#[verify::test]
pub fn test_insert_empty() {
    let v = insert(Vec::new(), 0, 7);
    assert!(v.len() == 1);
    assert!(v[0] == 7);
}

#[verify::test]
pub fn test_insert() {
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    let v = insert(v, 0, 0);
    let v = insert(v, 3, 3);
    let v = insert_at_len(v, 4);
    assert!(v.len() == 5);
    assert!(v[0] == 0);
    assert!(v[1] == 1);
    assert!(v[2] == 2);
    assert!(v[3] == 3);
    assert!(v[4] == 4);
}

#[cfg(test)]
mod tests {
    #[test]
    fn vec_insert() {
        super::test_insert_empty();
        super::test_insert();
    }

    #[test]
    #[should_panic]
    fn insert_past_len() {
        let _ = super::insert(Vec::new(), 1, 7);
    }
}
