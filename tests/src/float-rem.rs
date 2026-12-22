//@ [!lean] skip
// `%` on floats is C's `fmod`.
pub fn remainder32(x: f32, y: f32) -> f32 {
    x % y
}

pub fn remainder64(x: f64, y: f64) -> f64 {
    x % y
}
