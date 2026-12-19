//@ [!lean] skip
#![feature(f16)]
// f16 is the same constructors as f32 and f64, with another float type.
pub fn pick(x: f16, y: f16, first: bool) -> f16 {
    if first {
        x
    } else {
        y
    }
}

pub fn add(x: f16, y: f16) -> f16 {
    x + y
}
