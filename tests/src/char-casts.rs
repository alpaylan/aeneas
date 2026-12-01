//@ [!lean] skip
//! Casts from and to `char`.

pub fn char_to_u32(c: char) -> u32 {
    c as u32
}

/// Truncates the code point.
pub fn char_to_u8(c: char) -> u8 {
    c as u8
}

pub fn char_to_i64(c: char) -> i64 {
    c as i64
}

pub fn u8_to_char(x: u8) -> char {
    x as char
}

pub fn literal_to_u32() -> u32 {
    'a' as u32
}

pub fn is_ascii_digit(c: char) -> bool {
    let x = c as u32;
    48 <= x && x <= 57
}
