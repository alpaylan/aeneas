//@ [!lean] skip
//@ [lean] known-failure
//@ charon-args=--mir=optimized
// `transmute` is not supported, between floats and integers included: the
// float bit casts are `f64::to_bits` and `f64::from_bits`, which the Lean
// library models. In optimized MIR, `transmute` is a cast, which Aeneas
// rejects. (In the default MIR it is a call to the intrinsic
// `core::intrinsics::transmute`, which Aeneas extracts as an unknown external
// function, like any function it has no model of.)

pub fn bits(x: f64) -> u64 {
    unsafe { core::mem::transmute::<f64, u64>(x) }
}
