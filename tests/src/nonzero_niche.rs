//@ [!lean] skip
//@ [lean] subdir=NonzeroNiche
//@ charon-args=--extract-opaque-bodies --opaque=core --include=core::num::nonzero::_::new --include=core::num::nonzero::_::get --include=core::option::Option --include=core::num::nonzero::NonZero --include=core::num::niche_types::_
//! `NonZero::<T>::new` and `NonZero::<T>::get`, with the bodies of `core`, for the 12 integer
//! types. Both are transmutes: `new` from `T` to `Option<NonZero<T>>`, `get` from `NonZero<T>` to
//! `T`, with `T` a type parameter. Aeneas monomorphizes them at the integer types they are called
//! with, and translates the transmutes from the layout of the types: `NonZero<T>` is a
//! `#[repr(transparent)]` struct around `NonZeroTInner`, itself a `#[repr(transparent)]` struct
//! around the pattern type `T is 1..` (`T is ..0 | 1..` if `T` is signed), and Rust guarantees
//! that `Option<NonZero<T>>` has the layout of `T`, with `0` for `None`. So `new(n)` is
//! `if n == 0 { None } else { Some(n) }` and `get` is the identity.
//!
//! The cargo test below checks `new` and `get` exhaustively over `u8` and `i8`, and at the
//! bounds and around 0 for the other types; `tests/lean/NonzeroNiche/Properties.lean` checks the
//! same table on the translation.
use core::num::NonZero;

macro_rules! new_get {
    ($($new:ident, $get:ident, $roundtrip:ident: $t:ty;)*) => {$(
        pub fn $new(n: $t) -> Option<NonZero<$t>> {
            NonZero::new(n)
        }

        pub fn $get(n: NonZero<$t>) -> $t {
            n.get()
        }

        /// `get (new n)`, `0` for `None`.
        pub fn $roundtrip(n: $t) -> $t {
            match NonZero::new(n) {
                Some(x) => x.get(),
                None => 0,
            }
        }
    )*};
}

new_get! {
    new_u8, get_u8, roundtrip_u8: u8;
    new_u16, get_u16, roundtrip_u16: u16;
    new_u32, get_u32, roundtrip_u32: u32;
    new_u64, get_u64, roundtrip_u64: u64;
    new_u128, get_u128, roundtrip_u128: u128;
    new_usize, get_usize, roundtrip_usize: usize;
    new_i8, get_i8, roundtrip_i8: i8;
    new_i16, get_i16, roundtrip_i16: i16;
    new_i32, get_i32, roundtrip_i32: i32;
    new_i64, get_i64, roundtrip_i64: i64;
    new_i128, get_i128, roundtrip_i128: i128;
    new_isize, get_isize, roundtrip_isize: isize;
}

#[cfg(test)]
mod tests {
    use super::*;

    macro_rules! check {
        ($t:ty, $new:ident, $roundtrip:ident, $values:expr) => {
            for n in $values {
                let n: $t = n;
                assert_eq!($new(n).is_none(), n == 0);
                assert_eq!(
                    $new(n).map(|x| x.get()),
                    if n == 0 { None } else { Some(n) }
                );
                assert_eq!($roundtrip(n), n);
            }
        };
    }

    macro_rules! bounds {
        ($t:ty) => {
            [
                <$t>::MIN,
                <$t>::MIN.wrapping_add(1),
                0 as $t,
                1 as $t,
                <$t>::MAX.wrapping_sub(1),
                <$t>::MAX,
            ]
            .into_iter()
            .chain([(0 as $t).wrapping_sub(1), 2 as $t])
        };
    }

    #[test]
    fn new_and_get() {
        check!(u8, new_u8, roundtrip_u8, u8::MIN..=u8::MAX);
        check!(i8, new_i8, roundtrip_i8, i8::MIN..=i8::MAX);
        check!(u16, new_u16, roundtrip_u16, bounds!(u16));
        check!(u32, new_u32, roundtrip_u32, bounds!(u32));
        check!(u64, new_u64, roundtrip_u64, bounds!(u64));
        check!(u128, new_u128, roundtrip_u128, bounds!(u128));
        check!(usize, new_usize, roundtrip_usize, bounds!(usize));
        check!(i16, new_i16, roundtrip_i16, bounds!(i16));
        check!(i32, new_i32, roundtrip_i32, bounds!(i32));
        check!(i64, new_i64, roundtrip_i64, bounds!(i64));
        check!(i128, new_i128, roundtrip_i128, bounds!(i128));
        check!(isize, new_isize, roundtrip_isize, bounds!(isize));
        assert_eq!(get_u8(NonZero::new(7).unwrap()), 7);
        assert_eq!(get_i8(NonZero::new(-7).unwrap()), -7);
    }
}
