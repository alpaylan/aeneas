//@ [!lean] skip
#![feature(f128)]
// f128 is the same constructors as f32 and f64, with another float type.
pub fn add(x: f128, y: f128) -> f128 {
    x + y
}
