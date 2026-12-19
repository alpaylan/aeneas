//@ [!lean] skip
//@ [lean] subdir=MirLoweredOps
//@ charon-args=--mir=optimized
#![feature(register_tool, core_intrinsics, pattern_types)]
#![register_tool(verify)]
#![allow(internal_features)]
//! MIR operations that only appear once rustc has lowered the intrinsics (the MIR of `core`
//! from which `-no-builtin` translates the standard library), hence `--mir=optimized`:
//! - `a cmp b` (`BinOp::Cmp`, from `three_way_compare`, used by `Ord::cmp` on the primitive
//!   types), expanded by `PrePasses.expand_three_way_compare`;
//! - `ub_checks()` and `overflow_checks()` (`NullOp`), which evaluate to the settings the
//!   crate was compiled with;
//! - pattern types (`u32 is 1..`, the niche types of `NonZero`), erased to their base type by
//!   `PrePasses.erase_pattern_types`, and the transmutes between a pattern type and its base
//!   type, which become the identity.
use core::cmp::Ordering;
use core::pat::pattern_type;

pub fn cmp_u32(a: u32, b: u32) -> Ordering {
    core::intrinsics::three_way_compare(a, b)
}

pub fn cmp_i8(a: i8, b: i8) -> Ordering {
    core::intrinsics::three_way_compare(a, b)
}

pub fn cmp_char(a: char, b: char) -> Ordering {
    core::intrinsics::three_way_compare(a, b)
}

pub fn ub_checks() -> bool {
    core::intrinsics::ub_checks()
}

pub fn overflow_checks() -> bool {
    core::intrinsics::overflow_checks()
}

pub fn nonzero_get(x: pattern_type!(u32 is 1..)) -> u32 {
    unsafe { core::mem::transmute(x) }
}

pub fn nonzero_new(x: u32) -> Option<pattern_type!(u32 is 1..)> {
    if x == 0 {
        None
    } else {
        Some(unsafe { core::mem::transmute(x) })
    }
}

fn is(o: Ordering, expected: i8) -> bool {
    match o {
        Ordering::Less => expected == -1,
        Ordering::Equal => expected == 0,
        Ordering::Greater => expected == 1,
    }
}

#[verify::test]
pub fn test_mir_lowered_ops() {
    assert!(is(cmp_u32(1, 2), -1));
    assert!(is(cmp_u32(2, 2), 0));
    assert!(is(cmp_u32(u32::MAX, 0), 1));
    assert!(is(cmp_i8(-128, 127), -1));
    assert!(is(cmp_i8(-1, -1), 0));
    assert!(is(cmp_i8(0, -1), 1));
    assert!(is(cmp_char('a', 'b'), -1));
    assert!(is(cmp_char('z', 'a'), 1));
    // The runtime checks of a build with debug assertions (the default of `charon` and of
    // `rustc --test`).
    assert!(ub_checks() == cfg!(debug_assertions));
    assert!(overflow_checks() == cfg!(debug_assertions));
    assert!(match nonzero_new(7) {
        Some(x) => nonzero_get(x) == 7,
        None => false,
    });
    assert!(match nonzero_new(0) {
        Some(_) => false,
        None => true,
    });
}

#[cfg(test)]
mod tests {
    #[test]
    fn mir_lowered_ops() {
        super::test_mir_lowered_ops();
    }
}
