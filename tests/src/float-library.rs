//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
// The float library as extraction reaches it: inherent methods, constants, trait
// implementations (directly and through generic code), `From`, `to_int_unchecked` and libm.
use core::cmp::Ordering;

pub fn methods(x: f64, y: f64) -> f64 {
    x.abs().sqrt().mul_add(y, 1.0).floor() + x.copysign(y)
}

pub fn min_max(x: f32, y: f32) -> (f32, f32) {
    (x.min(y), x.max(y))
}

pub fn bits(x: f64) -> u64 {
    f64::from_bits(x.to_bits() ^ (1 << 63)).to_bits()
}

pub fn bytes(x: f32) -> [u8; 4] {
    f32::from_le_bytes(x.to_be_bytes()).to_le_bytes()
}

pub fn consts() -> (f64, f64, u32, i32) {
    (
        core::f64::consts::PI,
        f64::NAN,
        f64::MANTISSA_DIGITS,
        f64::MIN_EXP,
    )
}

pub fn predicates(x: f64) -> (bool, bool, Option<Ordering>, Ordering) {
    (
        x.is_nan(),
        x.is_sign_negative(),
        x.partial_cmp(&0.0),
        x.total_cmp(&0.0),
    )
}

pub fn generic_add<T: core::ops::Add<Output = T> + Copy>(x: T, y: T) -> T {
    x + y
}

pub fn generic_le<T: PartialOrd>(x: &T, y: &T) -> bool {
    x <= y
}

pub fn generic_default<T: Default + Clone>() -> T {
    T::default().clone()
}

pub fn through_generics(x: f64, y: f64) -> (f64, bool, f64) {
    (generic_add(x, y), generic_le(&x, &y), generic_default())
}

pub fn from_int(x: i32, y: u8) -> f64 {
    f64::from(x) + f64::from(y)
}

pub fn unchecked(x: f64) -> i32 {
    unsafe { x.to_int_unchecked::<i32>() }
}

pub fn libm(x: f64) -> f64 {
    x.sin() + x.ln_1p() + x.powi(3)
}

#[verify::test]
pub fn test_library() {
    assert!(methods(4.0, 2.0) == 9.0);
    assert!(min_max(1.0, 2.0).0 == 1.0);
    assert!(bits(1.0) == (-1.0f64).to_bits());
    assert!(bytes(1.0)[0] == 0x3f);
    assert!(consts().2 == 53);
    assert!(predicates(-1.0).1);
    assert!(through_generics(1.0, 2.0).0 == 3.0);
    assert!(from_int(-3, 4) == 1.0);
    assert!(unchecked(-2.5) == -2);
}
