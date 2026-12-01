//@ [!lean] skip
//@ [lean] subdir=UsizeBytes
//! `to_le_bytes` & co. are only modelled for the fixed-width integer types:
//! on `usize`/`isize` they must be extracted as external functions, not to a
//! `core.num.Usize.to_le_bytes` that the library doesn't define.

pub fn u32_to_le_bytes(x: u32) -> [u8; 4] {
    x.to_le_bytes()
}

pub fn usize_to_le_bytes(x: usize) -> [u8; 8] {
    x.to_le_bytes()
}

pub fn isize_from_be_bytes(a: [u8; 8]) -> isize {
    isize::from_be_bytes(a)
}
