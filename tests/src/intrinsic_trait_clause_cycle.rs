//@ [!lean] skip
//@ [lean] subdir=IntrinsicTraitClauseCycle
#![feature(register_tool, intrinsics)]
#![register_tool(verify)]
#![allow(internal_features)]
//! The shape of `impl Ord for u32` in `core`: `min` calls the intrinsic
//! `integer_min<T: IntegerPrimitive>`, and `IntegerPrimitive: Ord`. The trait ref passed to
//! the intrinsic makes the impls and `min` mutually recursive, which Aeneas does not support.
//! The trait clauses of an intrinsic carry no information when its signature does not use
//! them, so `PrePasses.erase_intrinsic_trait_clauses` erases them and
//! `PrePasses.split_mixed_groups` recomputes the strongly connected components of the groups
//! which were recursive: the impls and `my_min` are no longer in a group.

pub trait Prim: Copy + MyOrd {}

pub trait MyOrd: Sized {
    fn my_min(self, other: Self) -> Self;
}

impl Prim for u32 {}

impl MyOrd for u32 {
    fn my_min(self, other: u32) -> u32 {
        integer_min(self, other)
    }
}

#[rustc_intrinsic]
pub const fn integer_min<T: Prim>(a: T, b: T) -> T;

pub fn use_min(a: u32, b: u32) -> u32 {
    a.my_min(b)
}
