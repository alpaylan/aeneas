//@ [!lean] skip
//@ [lean] subdir=EnumLargeDiscriminant
#![feature(register_tool)]
#![register_tool(verify)]
//! Enumerations whose discriminants do not fit in an OCaml `int` (63 bits): `core` has one
//! (`core::ptr::alignment::AlignmentEnum`, up to `1 << 63`), and translating it used to abort
//! the whole crate with `Z.Overflow`.

/// Like `AlignmentEnum`: the powers of two up to `1 << 63`.
#[repr(u64)]
#[derive(Clone, Copy)]
pub enum Shift {
    Shl0 = 1 << 0,
    Shl61 = 1 << 61,
    Shl62 = 1 << 62,
    Shl63 = 1 << 63,
}

/// The extremes of the signed and the 128-bit discriminants.
#[repr(i64)]
#[derive(Clone, Copy)]
pub enum Extreme64 {
    Min = i64::MIN,
    Max = i64::MAX,
}

#[repr(u128)]
#[derive(Clone, Copy)]
pub enum Wide {
    Zero = 0,
    Max = u128::MAX,
}

#[repr(i128)]
#[derive(Clone, Copy)]
pub enum WideSigned {
    Min = i128::MIN,
    Max = i128::MAX,
}

pub fn shift_value(s: Shift) -> u64 {
    s as u64
}

pub fn extreme_value(e: Extreme64) -> i64 {
    e as i64
}

pub fn wide_value(w: Wide) -> u128 {
    w as u128
}

pub fn wide_signed_value(w: WideSigned) -> i128 {
    w as i128
}

#[verify::test]
pub fn test_enum_large_discriminant() {
    assert!(shift_value(Shift::Shl62) == 1 << 62);
    assert!(shift_value(Shift::Shl63) == 1 << 63);
    assert!(extreme_value(Extreme64::Min) == i64::MIN);
    assert!(wide_value(Wide::Max) == u128::MAX);
    assert!(wide_signed_value(WideSigned::Min) == i128::MIN);
}

#[cfg(test)]
mod tests {
    #[test]
    fn enum_large_discriminant() {
        super::test_enum_large_discriminant();
    }
}
