//@ [!lean] skip
//@ [lean] subdir=FloatNoBuiltinNumSource
//@ charon-args=--remove-adt-clauses --remove-unused-clauses --extract-opaque-bodies
//@ charon-args=--opaque core::fmt::* --opaque core::iter::* --opaque core::str::* --opaque core::slice::*
//@ charon-args=--opaque core::array::* --opaque core::hash::* --opaque core::panicking::* --opaque alloc::* --opaque std::*
//@ [lean] aeneas-args=-all-computable -split-files -no-builtin core::num::*
#![feature(register_tool)]
#![register_tool(verify)]
//! The float items that the service's recipe (`-no-builtin core::num::*`, with
//! `--extract-opaque-bodies`) translates from their source: `core::num::FpCategory`, the one
//! float item under `core::num` that has a model, and `f32::classify` and `f64::classify`, whose
//! models return the model of `FpCategory` and are removed with it (the filters are closed under
//! the dependencies of the models). Every other float item keeps its model:
//! `float_no_builtin_num_model.rs`.
//!
//! The source of `classify` reads `to_bits`, whose model fails with `nondeterministic` on a NaN
//! whose sign and payload Rust does not specify: the NaN that an operation or a constant
//! evaluation computes. Classifying such a NaN fails instead of returning `Nan`
//! (`tests/lean/FloatNoBuiltinNumSource.lean`); a NaN that `from_bits` builds has known bits and
//! is classified exactly. `-builtin core::num::FpCategory` keeps the models, which classify every
//! NaN as `Nan`: `float_no_builtin_num_keep_fp_category.rs`.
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

#[verify::test]
pub fn test_classify() {
    assert!(matches!(classify32(1.5), FpCategory::Normal));
    assert!(matches!(classify32(-0.0), FpCategory::Zero));
    assert!(matches!(classify32(1e-45), FpCategory::Subnormal));
    assert!(matches!(
        classify32(const { 1.0f32 / 0.0 }),
        FpCategory::Infinite
    ));
    // A NaN with known bits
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
        classify64(f64::from_bits(0xfff0_0000_0000_0001)),
        FpCategory::Nan
    ));
    assert!(matches!(
        classify_quotient32(1.0, 0.0),
        FpCategory::Infinite
    ));
    assert!(matches!(classify_quotient64(1.0, 4.0), FpCategory::Normal));
    assert!(matches!(classify_quotient64(5e-324, 2.0), FpCategory::Zero));
}

#[cfg(test)]
mod tests {
    use core::num::FpCategory;

    #[test]
    fn native() {
        super::test_classify();
        // The NaN of a constant evaluation or of an operation
        assert!(matches!(
            super::classify32(const { 0.0f32 / 0.0 }),
            FpCategory::Nan
        ));
        assert!(matches!(
            super::classify64(const { 0.0f64 / 0.0 }),
            FpCategory::Nan
        ));
        assert!(matches!(
            super::classify_quotient32(0.0, 0.0),
            FpCategory::Nan
        ));
        assert!(matches!(
            super::classify_quotient64(0.0, 0.0),
            FpCategory::Nan
        ));
    }
}
