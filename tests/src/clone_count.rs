//@ [!lean] skip
//@ [lean] subdir=CloneCount
#![feature(register_tool)]
#![register_tool(verify)]
//! How many times `vec![x; n]`, `Vec::resize` and `<[T]>::fill` clone their value. Each clones
//! `n - 1` times and moves the value itself into the last slot (`alloc/src/vec/spec_extend_with.rs`,
//! `core/src/slice/specialize.rs`); `resize` to a length that is not larger only truncates.
//! `Fussy`'s `clone` panics on 0, so a model that clones once too often fails where Rust doesn't.

pub struct Fussy(pub u8);

impl Clone for Fussy {
    fn clone(&self) -> Self {
        assert!(self.0 != 0);
        Fussy(self.0)
    }
}

pub fn from_elem(x: Fussy, n: usize) -> Vec<Fussy> {
    vec![x; n]
}

pub fn resize(mut v: Vec<Fussy>, n: usize, x: Fussy) -> Vec<Fussy> {
    v.resize(n, x);
    v
}

pub fn fill(mut v: Vec<Fussy>, x: Fussy) -> Vec<Fussy> {
    v.fill(x);
    v
}

fn two(a: u8, b: u8) -> Vec<Fussy> {
    let mut v = Vec::new();
    v.push(Fussy(a));
    v.push(Fussy(b));
    v
}

/// `vec![x; 0]` and `vec![x; 1]` don't clone.
#[verify::test]
pub fn test_from_elem() {
    let v = from_elem(Fussy(0), 0);
    assert!(v.len() == 0);
    let v = from_elem(Fussy(0), 1);
    assert!(v.len() == 1);
    assert!(v[0].0 == 0);
    let v = from_elem(Fussy(3), 3);
    assert!(v.len() == 3);
    assert!(v[0].0 == 3 && v[1].0 == 3 && v[2].0 == 3);
}

/// Growing by one, keeping the length and shrinking don't clone.
#[verify::test]
pub fn test_resize() {
    let v = resize(Vec::new(), 1, Fussy(0));
    assert!(v.len() == 1);
    assert!(v[0].0 == 0);
    let v = resize(two(1, 2), 3, Fussy(0));
    assert!(v.len() == 3);
    assert!(v[0].0 == 1 && v[1].0 == 2 && v[2].0 == 0);
    let v = resize(two(1, 2), 2, Fussy(0));
    assert!(v.len() == 2);
    assert!(v[0].0 == 1 && v[1].0 == 2);
    let v = resize(two(1, 2), 1, Fussy(0));
    assert!(v.len() == 1);
    assert!(v[0].0 == 1);
    let v = resize(two(1, 2), 4, Fussy(5));
    assert!(v.len() == 4);
    assert!(v[2].0 == 5 && v[3].0 == 5);
}

/// Filling zero or one element doesn't clone.
#[verify::test]
pub fn test_fill() {
    let v = fill(Vec::new(), Fussy(0));
    assert!(v.len() == 0);
    let mut w = Vec::new();
    w.push(Fussy(1));
    let v = fill(w, Fussy(0));
    assert!(v.len() == 1);
    assert!(v[0].0 == 0);
    let v = fill(two(1, 2), Fussy(4));
    assert!(v.len() == 2);
    assert!(v[0].0 == 4 && v[1].0 == 4);
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::panic::catch_unwind;

    fn ones(len: usize) -> Vec<Fussy> {
        (0..len).map(|_| Fussy(1)).collect()
    }

    /// The failure sets on small lengths (checked on the Lean side by `#guard`s in
    /// `tests/lean/CloneCount/Properties.lean`).
    #[test]
    fn failure_sets() {
        std::panic::set_hook(Box::new(|_| {}));
        for x in 0..2u8 {
            for n in 0..9 {
                let fails = catch_unwind(|| from_elem(Fussy(x), n)).is_err();
                assert_eq!(fails, x == 0 && n >= 2);
            }
            for len in 0..6 {
                for n in 0..9 {
                    let fails = catch_unwind(|| resize(ones(len), n, Fussy(x))).is_err();
                    assert_eq!(fails, x == 0 && n >= len + 2);
                }
                let fails = catch_unwind(|| fill(ones(len), Fussy(x))).is_err();
                assert_eq!(fails, x == 0 && len >= 2);
            }
        }
        let _ = std::panic::take_hook();
    }

    #[test]
    fn clone_count() {
        test_from_elem();
        test_resize();
        test_fill();
    }

    /// Two elements need one clone, which panics.
    #[test]
    #[should_panic]
    fn from_elem_two() {
        let _ = from_elem(Fussy(0), 2);
    }

    #[test]
    #[should_panic]
    fn resize_by_two() {
        let _ = resize(Vec::new(), 2, Fussy(0));
    }

    #[test]
    #[should_panic]
    fn fill_two() {
        let _ = fill(two(1, 2), Fussy(0));
    }
}
