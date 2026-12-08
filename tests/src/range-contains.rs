//@ [!lean] skip
//! `Range::contains` and `RangeInclusive::contains`, including an exhausted inclusive range
//! (which contains nothing) and a `Range` of floats (whose comparisons are partial).

pub fn in_range(x: i32) -> bool {
    (0..56).contains(&x)
}

pub fn in_range_inclusive(x: i32) -> bool {
    (0..=56).contains(&x)
}

pub fn exhausted_contains() -> bool {
    let mut r = 0..=0u32;
    let _ = r.next();
    r.contains(&0)
}

pub fn float_range(x: f32) -> bool {
    (0.0f32..1.0).contains(&x)
}
