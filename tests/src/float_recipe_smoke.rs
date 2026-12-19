//@ [!lean] skip
//@ [lean] subdir=FloatRecipeSmoke
//@ charon-args=--remove-adt-clauses --remove-unused-clauses --extract-opaque-bodies
//@ charon-args=--opaque core::fmt::* --opaque core::iter::* --opaque core::str::* --opaque core::slice::*
//@ charon-args=--opaque core::array::* --opaque core::hash::* --opaque core::panicking::* --opaque alloc::* --opaque std::*
//@ [lean] aeneas-args=-all-computable -split-files -no-builtin core::num::*
#![feature(register_tool)]
#![register_tool(verify)]
//! The float smoke test of the service's recipe: this file goes through the Charon and Aeneas
//! options the service uses (`--extract-opaque-bodies`, `-no-builtin core::num::*`, ...), and
//! its translation must build with no `sorry` and no axiom beyond `propext`, `Classical.choice`
//! and `Quot.sound` (`tests/lean/FloatRecipeSmoke.lean` checks it).
//!
//! It covers the float operations that are not library calls: the arithmetic of `f32` and
//! `f64` (with the compound assignments), their comparisons, and the `as` casts between them and
//! from and to every integer type. The `#[verify::test]` functions check the results on the
//! translation, and the native test runs them on Rust: rounding, signed zeros, infinities, NaN
//! and the saturation of the casts to integers.

pub fn arith32(x: f32, y: f32) -> (f32, f32, f32, f32, f32) {
    (x + y, x - y, x * y, x / y, x % y)
}

pub fn arith64(x: f64, y: f64) -> (f64, f64, f64, f64, f64) {
    (x + y, x - y, x * y, x / y, x % y)
}

pub fn neg32(x: f32) -> f32 {
    -x
}

pub fn neg64(x: f64) -> f64 {
    -x
}

pub fn compound32(mut x: f32, y: f32) -> f32 {
    x += y;
    x -= 0.25;
    x *= y;
    x /= 2.0;
    x %= 3.0;
    x
}

pub fn compound64(mut x: f64, y: f64) -> f64 {
    x += y;
    x -= 0.25;
    x *= y;
    x /= 2.0;
    x %= 3.0;
    x
}

pub fn cmp32(x: f32, y: f32) -> (bool, bool, bool, bool, bool, bool) {
    (x == y, x != y, x < y, x <= y, x > y, x >= y)
}

pub fn cmp64(x: f64, y: f64) -> (bool, bool, bool, bool, bool, bool) {
    (x == y, x != y, x < y, x <= y, x > y, x >= y)
}

pub fn widen(x: f32) -> f64 {
    x as f64
}

pub fn narrow(x: f64) -> f32 {
    x as f32
}

pub fn from_signed32(
    a: i8,
    b: i16,
    c: i32,
    d: i64,
    e: i128,
    f: isize,
) -> (f32, f32, f32, f32, f32, f32) {
    (a as f32, b as f32, c as f32, d as f32, e as f32, f as f32)
}

pub fn from_unsigned32(
    a: u8,
    b: u16,
    c: u32,
    d: u64,
    e: u128,
    f: usize,
) -> (f32, f32, f32, f32, f32, f32) {
    (a as f32, b as f32, c as f32, d as f32, e as f32, f as f32)
}

pub fn from_signed64(
    a: i8,
    b: i16,
    c: i32,
    d: i64,
    e: i128,
    f: isize,
) -> (f64, f64, f64, f64, f64, f64) {
    (a as f64, b as f64, c as f64, d as f64, e as f64, f as f64)
}

pub fn from_unsigned64(
    a: u8,
    b: u16,
    c: u32,
    d: u64,
    e: u128,
    f: usize,
) -> (f64, f64, f64, f64, f64, f64) {
    (a as f64, b as f64, c as f64, d as f64, e as f64, f as f64)
}

pub fn to_signed32(x: f32) -> (i8, i16, i32, i64, i128, isize) {
    (x as i8, x as i16, x as i32, x as i64, x as i128, x as isize)
}

pub fn to_unsigned32(x: f32) -> (u8, u16, u32, u64, u128, usize) {
    (x as u8, x as u16, x as u32, x as u64, x as u128, x as usize)
}

pub fn to_signed64(x: f64) -> (i8, i16, i32, i64, i128, isize) {
    (x as i8, x as i16, x as i32, x as i64, x as i128, x as isize)
}

pub fn to_unsigned64(x: f64) -> (u8, u16, u32, u64, u128, usize) {
    (x as u8, x as u16, x as u32, x as u64, x as u128, x as usize)
}

#[verify::test]
pub fn test_arith() {
    // Exact results
    let (s, d, p, q, r) = arith32(7.5, 2.0);
    assert!(s == 9.5 && d == 5.5 && p == 15.0 && q == 3.75 && r == 1.5);
    let (s, d, p, q, r) = arith64(-7.5, 2.0);
    assert!(s == -5.5 && d == -9.5 && p == -15.0 && q == -3.75 && r == -1.5);
    // Rounding: `0.1 + 0.2` is `0.3` in binary32 but not in binary64
    let (s, _, p, _, r) = arith32(0.1, 0.2);
    assert!(s == 0.3 && p == 0.020000001 && r == 0.1);
    let (s, _, p, _, r) = arith64(0.1, 0.2);
    assert!(s != 0.3 && s == 0.30000000000000004 && p == 0.020000000000000004 && r == 0.1);
    // Infinities, signed zeros and NaN
    let (_, _, _, q, r) = arith32(1.0, 0.0);
    assert!(q > 3.4028235e38 && r != r);
    let (_, _, p, q, _) = arith64(-1.0, 0.0);
    assert!(p == 0.0 && 1.0 / p < 0.0 && q < -1.7976931348623157e308);
    let (s, d, p, q, r) = arith64(0.0, 0.0);
    assert!(s == 0.0 && d == 0.0 && p == 0.0 && q != q && r != r);
    assert!(neg32(0.0) == 0.0 && 1.0 / neg32(0.0) < 0.0 && neg32(-2.5) == 2.5);
    assert!(neg64(0.0) == 0.0 && 1.0 / neg64(0.0) < 0.0 && neg64(1e308) == -1e308);
    // Compound assignments: `((1.5 + 2) - 0.25) * 2 / 2 % 3`
    assert!(compound32(1.5, 2.0) == 0.25 && compound64(1.5, 2.0) == 0.25);
}

#[verify::test]
pub fn test_cmp() {
    assert!(cmp32(1.0, 2.0) == (false, true, true, true, false, false));
    assert!(cmp32(2.0, 1.0) == (false, true, false, false, true, true));
    assert!(cmp64(-0.0, 0.0) == (true, false, false, true, false, true));
    let nan = 0.0 / 0.0;
    assert!(cmp32(nan, nan) == (false, true, false, false, false, false));
    assert!(cmp64(nan as f64, 1.0) == (false, true, false, false, false, false));
    assert!(cmp64(-1e308 * 10.0, -1e308) == (false, true, true, true, false, false));
}

#[verify::test]
pub fn test_float_casts() {
    assert!(widen(0.1) == 0.10000000149011612 && widen(-0.0) == 0.0 && 1.0 / widen(-0.0) < 0.0);
    assert!(
        narrow(0.1) == 0.1 && narrow(16777217.0) == 16777216.0 && narrow(16777219.0) == 16777220.0
    );
    assert!(narrow(1e300) > 3.4028235e38 && narrow(-1e-300) == 0.0 && 1.0 / narrow(-1e-300) < 0.0);
    assert!(narrow(1.401298464324817e-45) == 1e-45);
    assert!(widen(0.0 / 0.0) != widen(0.0 / 0.0));
}

#[verify::test]
pub fn test_int_to_float() {
    let (a, b, c, d, e, f) = from_signed32(
        -128,
        -32768,
        16777217,
        -9223372036854775808,
        -170141183460469231731687303715884105728,
        -3,
    );
    assert!(a == -128.0 && b == -32768.0 && c == 16777216.0);
    assert!(d == -9223372036854775808.0 && e == -1.7014118e38 && f == -3.0);
    let (a, b, c, d, e, f) = from_unsigned32(
        255,
        65535,
        4294967295,
        18446744073709551615,
        340282366920938463463374607431768211455,
        7,
    );
    assert!(a == 255.0 && b == 65535.0 && c == 4294967296.0 && d == 18446744073709551616.0);
    assert!(e > 3.4028235e38 && f == 7.0);
    let (a, b, c, d, e, f) = from_signed64(-1, 1000, -2147483648, 9007199254740993, 1 << 100, 5);
    assert!(a == -1.0 && b == 1000.0 && c == -2147483648.0 && d == 9007199254740992.0);
    assert!(e == 1267650600228229401496703205376.0 && f == 5.0);
    let (a, b, c, d, e, f) = from_unsigned64(
        0,
        1,
        16777217,
        18446744073709551615,
        340282366920938463463374607431768211455,
        9,
    );
    assert!(a == 0.0 && 1.0 / a > 0.0 && b == 1.0 && c == 16777217.0);
    assert!(d == 18446744073709551616.0 && e == 3.402823669209385e38 && f == 9.0);
}

#[verify::test]
pub fn test_float_to_int() {
    // Truncation toward zero
    assert!(to_signed32(-2.7) == (-2, -2, -2, -2, -2, -2));
    assert!(to_unsigned64(2.7) == (2, 2, 2, 2, 2, 2));
    // Saturation
    assert!(to_signed32(-300.5) == (-128, -300, -300, -300, -300, -300));
    assert!(to_unsigned32(300.5) == (255, 300, 300, 300, 300, 300));
    assert!(to_unsigned32(-300.5) == (0, 0, 0, 0, 0, 0));
    let (a, b, c, d, e, _) = to_signed64(1e20);
    assert!(a == 127 && b == 32767 && c == 2147483647 && d == 9223372036854775807);
    assert!(e == 100000000000000000000);
    let (a, b, c, d, e, _) = to_unsigned64(1e40);
    assert!(a == 255 && b == 65535 && c == 4294967295 && d == 18446744073709551615);
    assert!(e == 340282366920938463463374607431768211455);
    let (a, b, c, d, e, _) = to_signed32(-1.0 / 0.0);
    assert!(a == -128 && b == -32768 && c == -2147483648 && d == -9223372036854775808);
    assert!(e == -170141183460469231731687303715884105728);
    // NaN is zero
    assert!(to_signed32(0.0 / 0.0) == (0, 0, 0, 0, 0, 0));
    assert!(to_unsigned64(0.0 / 0.0) == (0, 0, 0, 0, 0, 0));
}

#[cfg(test)]
mod tests {
    #[test]
    fn native() {
        super::test_arith();
        super::test_cmp();
        super::test_float_casts();
        super::test_int_to_float();
        super::test_float_to_int();
    }
}
