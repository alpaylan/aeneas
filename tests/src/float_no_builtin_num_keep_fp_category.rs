//@ [!lean] skip
//@ [lean] subdir=FloatNoBuiltinNumKeepFpCategory
//@ charon-args=--remove-adt-clauses --remove-unused-clauses --extract-opaque-bodies
//@ charon-args=--opaque core::fmt::* --opaque core::iter::* --opaque core::str::* --opaque core::slice::*
//@ charon-args=--opaque core::array::* --opaque core::hash::* --opaque core::panicking::* --opaque alloc::* --opaque std::*
//@ [lean] aeneas-args=-all-computable -split-files -no-builtin core::num::* -builtin core::num::FpCategory
#![feature(register_tool)]
#![register_tool(verify)]
//! `float_no_builtin_num_source.rs` with `-builtin core::num::FpCategory` after the service's
//! `-no-builtin core::num::*`: `FpCategory` keeps its model, and so do `f32::classify` and
//! `f64::classify`, which depend on it. The models classify every NaN as `Nan`, including the
//! NaN of an operation or of a constant evaluation, whose bits Rust does not specify.
use core::num::FpCategory;

pub fn classify32(x: f32) -> FpCategory {
    x.classify()
}

pub fn classify64(x: f64) -> FpCategory {
    x.classify()
}

/// The category of a quotient: a NaN if `x` and `y` are zeros
pub fn classify_quotient32(x: f32, y: f32) -> FpCategory {
    (x / y).classify()
}

pub fn classify_quotient64(x: f64, y: f64) -> FpCategory {
    (x / y).classify()
}

/// The discriminant of the category
pub fn category_index(x: f64) -> u8 {
    x.classify() as u8
}

#[verify::test]
pub fn test_classify() {
    assert!(matches!(classify32(1.5), FpCategory::Normal));
    assert!(matches!(classify32(-0.0), FpCategory::Zero));
    assert!(matches!(classify32(1e-45), FpCategory::Subnormal));
    assert!(matches!(
        classify32(const { 1.0f32 / 0.0 }),
        FpCategory::Infinite
    ));
    assert!(matches!(
        classify32(const { 0.0f32 / 0.0 }),
        FpCategory::Nan
    ));
    assert!(matches!(
        classify32(f32::from_bits(0x7fc0_0000)),
        FpCategory::Nan
    ));
    assert!(matches!(classify64(-1e308), FpCategory::Normal));
    assert!(matches!(classify64(0.0), FpCategory::Zero));
    assert!(matches!(classify64(5e-324), FpCategory::Subnormal));
    assert!(matches!(
        classify64(const { -1.0f64 / 0.0 }),
        FpCategory::Infinite
    ));
    assert!(matches!(
        classify64(const { 0.0f64 / 0.0 }),
        FpCategory::Nan
    ));
    assert!(matches!(
        classify_quotient32(1.0, 0.0),
        FpCategory::Infinite
    ));
    assert!(matches!(classify_quotient64(1.0, 4.0), FpCategory::Normal));
    assert!(matches!(classify_quotient64(5e-324, 2.0), FpCategory::Zero));
    // An operation's NaN
    assert!(matches!(classify_quotient32(0.0, 0.0), FpCategory::Nan));
    assert!(matches!(classify_quotient64(0.0, 0.0), FpCategory::Nan));
    assert!(category_index(2.0) == FpCategory::Normal as u8);
    assert!(category_index(0.0) == FpCategory::Zero as u8);
}

#[cfg(test)]
mod tests {
    #[test]
    fn native() {
        super::test_classify();
    }
}
