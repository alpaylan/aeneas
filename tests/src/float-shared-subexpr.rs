//@ [!lean] skip
//! Float arithmetic bound to a variable that is used several times stays a `let`: inlining it
//! into every use duplicates the computation, exponentially in the length of a chain of such
//! variables (libm's polynomial kernels, `pow`, `tgamma`). A single-use variable is inlined.

/// libm's `k_sinf` (musl `__sindf`).
pub fn k_sinf(x: f64) -> f32 {
    const S1: f64 = -0.166666666416265235595;
    const S2: f64 = 0.0083333293858894631756;
    const S3: f64 = -0.000198393348360966317347;
    const S4: f64 = 0.0000027183114939898219064;
    let z = x * x;
    let w = z * z;
    let r = S3 + z * S4;
    let s = z * x;
    ((x + s * (S1 + z * S2)) + s * w * r) as f32
}

/// A chain of shared values: each is used twice by the next.
pub fn chain(x: f64) -> f64 {
    let a = x * x;
    let b = a * a + a;
    let c = b * b + b;
    let d = c * c + c;
    d * d + d
}

/// Negation and casts are float arithmetic too.
pub fn neg_cast(x: f32) -> f64 {
    let y = -(x as f64);
    y * y
}
