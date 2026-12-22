//@ [!lean] skip
//@ [lean] subdir=FloatNoBuiltinNumModel
//@ charon-args=--remove-adt-clauses --remove-unused-clauses --extract-opaque-bodies
//@ charon-args=--opaque core::fmt::* --opaque core::iter::* --opaque core::str::* --opaque core::slice::*
//@ charon-args=--opaque core::array::* --opaque core::hash::* --opaque core::panicking::* --opaque alloc::* --opaque std::*
//@ [lean] aeneas-args=-all-computable -split-files -no-builtin core::num::*
#![feature(register_tool)]
#![register_tool(verify)]
//! The float items that keep their model under the service's recipe (`-no-builtin
//! core::num::*`, with `--extract-opaque-bodies`): every float item but `core::num::FpCategory`
//! and `classify` (`float_no_builtin_num_source.rs`). The models of the float library are
//! bound to `core::f32`, `core::f64` (methods and constants), `std::f32`, `std::f64` (the
//! methods of `std`, such as `sqrt`) and to the traits of `core::clone`, `core::cmp`,
//! `core::convert`, `core::default` and `core::ops`, which `core::num::*` does not select.
//!
//! The translation calls the models (`core.f32.F32.to_bits`, ...) and does not translate their
//! bodies, which Charon extracts: the body of `to_bits` is a `transmute`, which Aeneas does not
//! translate. `is_subnormal` keeps its model although its source calls `classify`, which is
//! translated from its source: a model depends on the items its signature mentions, not on its
//! body.

pub fn bits32(x: f32) -> u32 {
    x.to_bits()
}

pub fn from_bits64(b: u64) -> f64 {
    f64::from_bits(b)
}

pub fn predicates(x: f32) -> (bool, bool, bool, bool) {
    (
        x.is_nan(),
        x.is_finite(),
        x.is_subnormal(),
        x.is_sign_negative(),
    )
}

pub fn methods(x: f64, y: f64) -> f64 {
    x.abs().sqrt().mul_add(y, 1.0).floor() + x.copysign(y)
}

pub fn consts() -> (f32, f32, f64, u32) {
    (
        f32::EPSILON,
        f32::MAX,
        core::f64::consts::PI,
        f64::MANTISSA_DIGITS,
    )
}

pub fn same<T: Clone + PartialEq + Default>(x: &T) -> (bool, bool) {
    (x.clone() == *x, T::default() == *x)
}

pub fn through_traits(x: f32, y: f64) -> ((bool, bool), (bool, bool)) {
    (same(&x), same(&y))
}

pub fn convert(a: u16, b: i32, c: f32) -> (f32, f64, f64) {
    (f32::from(a), f64::from(b), f64::from(c))
}

#[verify::test]
pub fn test_model() {
    assert!(bits32(1.0) == 0x3f80_0000 && bits32(-0.0) == 0x8000_0000);
    assert!(from_bits64(0x4000_0000_0000_0000) == 2.0);
    assert!(from_bits64(0x7ff8_0000_0000_0000) != from_bits64(0x7ff8_0000_0000_0000));
    assert!(predicates(1e-45) == (false, true, true, false));
    assert!(predicates(-1.0) == (false, true, false, true));
    assert!(methods(-4.0, 2.0) == 9.0);
    let (eps, max, pi, digits) = consts();
    assert!(eps == 1.1920929e-7 && max == 3.4028235e38 && pi == 3.141592653589793 && digits == 53);
    assert!(through_traits(0.0, 1.5) == ((true, true), (true, false)));
    assert!(convert(65535, -7, 0.1) == (65535.0, -7.0, 0.10000000149011612));
}

#[cfg(test)]
mod tests {
    #[test]
    fn native() {
        super::test_model();
    }
}
