//@ [!lean] skip
//@ [lean] subdir=SizeOfGeneric
#![feature(register_tool, core_intrinsics)]
#![register_tool(verify)]
#![allow(internal_features)]
//! `size_of::<T>()`, for a generic `T`: the generic definitions which need the size of a type
//! parameter take its `Sized` instance as an argument, and their callers choose it from the Rust
//! type. The tests compare the sizes with those that `rustc` gives: `cargo test` runs the same
//! assertions as the `#guard`s of the translation.

use std::mem::size_of;

/// The size of the type parameter
pub fn size<T>() -> usize {
    size_of::<T>()
}

/// All the types whose size is known
#[verify::test]
pub fn test_known_sizes() {
    assert!(size::<()>() == 0);
    assert!(size::<bool>() == 1);
    assert!(size::<char>() == 4);
    assert!(size::<u8>() == 1);
    assert!(size::<u16>() == 2);
    assert!(size::<u32>() == 4);
    assert!(size::<u64>() == 8);
    assert!(size::<u128>() == 16);
    assert!(size::<usize>() == 8);
    assert!(size::<i8>() == 1);
    assert!(size::<i16>() == 2);
    assert!(size::<i32>() == 4);
    assert!(size::<i64>() == 8);
    assert!(size::<i128>() == 16);
    assert!(size::<isize>() == 8);
    assert!(size::<f32>() == 4);
    assert!(size::<f64>() == 8);
}

/// The compiler intrinsic (it can only be called at compile time)
pub fn intrinsic_size<T>() -> usize {
    const { std::intrinsics::size_of::<T>() }
}

#[verify::test]
pub fn test_intrinsic() {
    assert!(intrinsic_size::<i16>() == 2);
    assert!(intrinsic_size::<char>() == 4);
}

/// The function which motivated this translation, in the parser of the integers of `core`
/// (`core::num::can_not_overflow`)
pub fn can_not_overflow<T>(radix: u32, is_signed_ty: bool, digits: &[u8]) -> bool {
    radix <= 16 && digits.len() <= size_of::<T>() * 2 - is_signed_ty as usize
}

#[verify::test]
pub fn test_can_not_overflow() {
    let digits = [0u8; 3];
    assert!(can_not_overflow::<u16>(10, false, &digits));
    assert!(can_not_overflow::<i16>(10, true, &digits));
    assert!(!can_not_overflow::<u8>(10, false, &digits));
    assert!(!can_not_overflow::<u16>(36, false, &digits));
}

// The functions take the sizes that they need themselves, and those that their callees need

/// Only needs the size of `U`
pub fn second<T, U>(_x: T) -> usize {
    size::<U>()
}

/// The sizes are chosen in the right order
pub fn swapped<T, U>(x: T, y: U) -> usize {
    second::<T, U>(x) * 100 + second::<U, T>(y)
}

pub fn recursive<T>(n: u32) -> usize {
    if n == 0 {
        0
    } else {
        size_of::<T>() + recursive::<T>(n - 1)
    }
}

pub fn is_even<T, U>(n: u32) -> usize {
    if n == 0 {
        size_of::<T>()
    } else {
        is_odd::<T, U>(n - 1)
    }
}

pub fn is_odd<T, U>(n: u32) -> usize {
    if n == 0 {
        size_of::<U>()
    } else {
        is_even::<T, U>(n - 1)
    }
}

pub fn in_loop<T>(n: usize) -> usize {
    let mut total = 0;
    let mut i = 0;
    while i < n {
        total += size_of::<T>();
        i += 1;
    }
    total
}

#[verify::test]
pub fn test_functions() {
    // A struct is fine as long as nothing needs its size
    assert!(second::<Buffer<u8>, u16>(Buffer { len: 0, last: 0 }) == 2);
    assert!(swapped::<u16, char>(0, 'a') == 402);
    assert!(recursive::<u16>(5) == 10);
    assert!(is_even::<u8, u64>(4) == 1);
    assert!(is_even::<u8, u64>(5) == 8);
    assert!(in_loop::<u128>(3) == 48);
}

// Methods, traits and associated constants

pub struct Buffer<T> {
    pub len: usize,
    pub last: T,
}

impl<T> Buffer<T> {
    pub const ITEM_BYTES: usize = size_of::<T>();

    pub fn bytes(&self) -> usize {
        self.len * size_of::<T>()
    }
}

pub trait Encode {
    const SELF_BYTES: usize;
    fn encoded_bytes(&self) -> usize;
}

/// The implementation takes the size
impl<T> Encode for Buffer<T> {
    const SELF_BYTES: usize = size_of::<usize>() + Self::ITEM_BYTES;
    fn encoded_bytes(&self) -> usize {
        Self::SELF_BYTES + self.bytes()
    }
}

/// Needs no size: it is in the implementation of `Encode`
pub fn encoded_twice<E: Encode>(x: &E) -> usize {
    2 * x.encoded_bytes()
}

/// The size of `Self` is only known in the implementations, which inherit these defaults
pub trait Primitive: Copy {
    const BYTES: usize = size_of::<Self>();
    fn bits(self) -> usize {
        8 * size_of::<Self>()
    }
}

impl Primitive for u32 {}
impl Primitive for i8 {
    fn bits(self) -> usize {
        80 + Self::BYTES
    }
}

pub fn bytes_and_bits<P: Primitive>(x: P) -> usize {
    1000 * P::BYTES + x.bits()
}

/// The type parameter of a method: all the implementations take its size, as soon as one needs it
pub trait Measure {
    fn measure<T>(&self) -> usize;
    fn measure_default<T>(&self) -> usize {
        size_of::<T>()
    }
}

impl Measure for u8 {
    fn measure<T>(&self) -> usize {
        size_of::<T>()
    }
}

impl<V> Measure for Buffer<V> {
    fn measure<T>(&self) -> usize {
        size_of::<V>() + self.len
    }
}

pub fn measure_with<M: Measure, T>(m: &M) -> usize {
    100 * m.measure::<T>() + m.measure_default::<T>()
}

/// Charon lifts the associated types to type parameters
pub fn item_size<I: Iterator>(_i: &I) -> usize {
    size_of::<I::Item>()
}

#[verify::test]
pub fn test_traits() {
    let b = Buffer { len: 3, last: 0u32 };
    assert!(Buffer::<u16>::ITEM_BYTES == 2);
    assert!(b.bytes() == 12);
    assert!(encoded_twice(&b) == 48);
    assert!(bytes_and_bits(0u32) == 4032);
    assert!(bytes_and_bits(0i8) == 1081);
    assert!(measure_with::<u8, u16>(&0) == 202);
    assert!(measure_with::<Buffer<u32>, u16>(&b) == 702);
    assert!(item_size(&(0u16..3)) == 2);
}

// Closures, functions as values, and constants

pub fn apply<F: Fn(usize) -> usize>(f: F, x: usize) -> usize {
    f(x)
}

pub fn in_closure<T>(n: usize) -> usize {
    apply(|x| x * size_of::<T>(), n)
}

pub fn call<F: FnOnce() -> usize>(f: F) -> usize {
    f()
}

pub fn as_value<T>() -> usize {
    call(size::<T>)
}

pub const HEADER_BYTES: usize = 2 * size_of::<u32>();

pub fn zeros() -> [u8; HEADER_BYTES] {
    [0; HEADER_BYTES]
}

#[verify::test]
pub fn test_values() {
    assert!(in_closure::<u64>(3) == 24);
    assert!(as_value::<char>() == 4);
    assert!(HEADER_BYTES == 8);
    assert!(zeros().len() == 8);
}

#[cfg(test)]
mod tests {
    #[test]
    fn rustc_gives_the_same_sizes() {
        super::test_known_sizes();
        super::test_intrinsic();
        super::test_can_not_overflow();
        super::test_functions();
        super::test_traits();
        super::test_values();
    }
}
