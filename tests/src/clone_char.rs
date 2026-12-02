//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! `Clone` (and `Copy`) on `char`, directly and through `Vec<char>`.

pub fn clone_char(c: &char) -> char {
    c.clone()
}

pub fn clone_chars(v: &Vec<char>) -> Vec<char> {
    v.clone()
}

pub fn copy_first<T: Copy>(v: &[T]) -> T {
    v[0]
}

#[verify::test]
pub fn test_clone_char() {
    assert!(clone_char(&'a') == 'a');
    let mut v = Vec::new();
    v.push('a');
    v.push('b');
    let w = clone_chars(&v);
    assert!(w.len() == 2);
    assert!(w[0] == 'a');
    assert!(w[1] == 'b');
    assert!(copy_first(&['x', 'y']) == 'x');
}
