//@ [!lean] skip
// `as` casts between floats and integers: truncating, saturating, NaN to zero.
pub fn cast32(x: f32) -> u32 {
    x as u32
}

pub fn cast64(x: f64) -> u64 {
    x as u64
}
