//@ [!lean] skip
//@ [lean] known-failure
//@ [lean] aeneas-args=-test-units
// The concrete interpreter (`-test-units`) does not model floats: it rejects
// every float operator before computing anything (its `==` is structural, which
// is not Rust's `==` on floats).

pub fn unit_float() {
    let x = 0.5f64;
    let y = x + x;
    assert!(y == 1.0);
}
