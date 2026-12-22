//@ [!fstar,coq] skip
//@ [fstar,coq] known-failure
// Floating-point numbers are only supported by the Lean backend: the other
// backends reject float types with one message, where the type is translated.

pub fn add(x: f64, y: f64) -> f64 {
    x + y
}
