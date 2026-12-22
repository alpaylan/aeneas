//@ [!lean] skip
//@ [lean] known-failure
//! The sizes which are not known are errors: Aeneas does not guess them.
//!
//! The layout of most types is up to the compiler, and the Lean type is not enough to know the
//! size: `&u8` and `Box<u8>` are translated to `U8`, whose size is 1.

use std::mem::size_of;

pub fn size<T>() -> usize {
    size_of::<T>()
}

pub struct Pair {
    pub x: u8,
    pub y: u32,
}

pub enum Direction {
    Up,
    Down,
}

pub fn struct_size() -> usize {
    size_of::<Pair>()
}

pub fn enum_size() -> usize {
    size::<Direction>()
}

pub fn tuple_size() -> usize {
    size::<(u8, u32)>()
}

pub fn array_size<T>() -> usize {
    size::<[T; 4]>()
}

pub fn shared_ref_size() -> usize {
    size::<&'static u8>()
}

pub fn box_size() -> usize {
    size::<Box<u8>>()
}

pub fn fn_pointer_size() -> usize {
    size::<fn(u8) -> u8>()
}

/// Fine: `u8` has a known size
pub fn known() -> usize {
    size::<u8>()
}

pub trait HasSize: Sized {
    fn size() -> usize {
        size_of::<Self>()
    }
}

/// Fine
impl HasSize for u16 {}

/// The default method needs the size of `Pair`
impl HasSize for Pair {}
