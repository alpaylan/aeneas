//@ [!lean] skip
//@ [lean] known-failure
// Casts between raw pointers to floats are rejected: the Lean model of raw
// pointer casts (`RawPtr.cast_scalar`) is over pointers to integers.

pub fn as_bits_ptr(x: *const f32) -> *const u32 {
    x as *const u32
}
