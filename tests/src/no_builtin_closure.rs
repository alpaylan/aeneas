//@ [!lean] skip
//@ [lean] subdir=NoBuiltinClosure
//@ charon-args=--remove-adt-clauses --remove-unused-clauses --extract-opaque-bodies
//@ charon-args=--opaque core::fmt::* --opaque core::iter::* --opaque core::str::* --opaque core::slice::*
//@ charon-args=--opaque core::array::* --opaque core::hash::* --opaque core::panicking::* --opaque alloc::* --opaque std::*
//@ [lean] aeneas-args=-all-computable -split-files -no-builtin core::num::*
#![feature(register_tool)]
#![register_tool(verify)]
//! The builtin filters are closed under the dependencies of the models. `-no-builtin
//! core::num::*` removes the model of `core::num::error::TryFromIntError`, so `TryFromIntError`
//! is translated from its source. The model of `<u32 as TryFrom<usize>>::try_from`, which is not
//! under `core::num`, returns the model of `TryFromIntError`: it is removed too, and
//! `try_from` is translated from its source, with the same `TryFromIntError` as the crate.
//! Without the closure, `narrow_res` returned the crate's `TryFromIntError` and called a model
//! which returns another type, and the Lean did not type-check.

pub fn narrow(x: usize) -> Option<u32> {
    u32::try_from(x).ok()
}

pub fn narrow_res(x: usize) -> Result<u32, core::num::TryFromIntError> {
    u32::try_from(x)
}

#[verify::test]
pub fn test_narrow() {
    assert!(matches!(narrow(5), Some(5)));
    assert!(matches!(narrow_res(4294967295), Ok(4294967295)));
}

#[cfg(test)]
mod tests {
    #[test]
    fn native() {
        super::test_narrow();
        assert!(super::narrow(1 << 32).is_none());
        assert!(super::narrow_res(1 << 40).is_err());
    }
}
