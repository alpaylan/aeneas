//@ [!lean] skip
// A NaN constant: Charon reports its bits, which Aeneas transports unchanged.
pub fn nan32() -> f32 {
    const { 0.0f32 / 0.0f32 }
}

pub fn nan64() -> f64 {
    const { 0.0f64 / 0.0f64 }
}
