//@ [!lean] skip
//! Indexing a slice with `..=end` (`RangeToInclusive<usize>`), shared and mutable, and `get`.

pub fn sum_prefix(a: &[u32; 4], i: usize) -> u32 {
    let mut s = 0;
    for x in &a[..=i] {
        s += *x;
    }
    s
}

pub fn len_prefix(a: &[u32], i: usize) -> usize {
    a[..=i].len()
}

pub fn get_prefix(a: &[u32], i: usize) -> Option<usize> {
    match a.get(..=i) {
        Some(p) => Some(p.len()),
        None => None,
    }
}

pub fn zero_prefix(a: &mut [u32], i: usize) {
    let p = &mut a[..=i];
    p[0] = 0;
}
