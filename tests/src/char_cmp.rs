//@ [!lean] skip
//@ [lean] subdir=CharCmp
#![feature(register_tool)]
#![register_tool(verify)]
//! Comparisons of chars (`<`, `<=`, `>`, `>=`): chars are ordered by their
//! code point.

pub fn lt(a: char, b: char) -> bool {
    a < b
}

pub fn le(a: char, b: char) -> bool {
    a <= b
}

pub fn gt(a: char, b: char) -> bool {
    a > b
}

pub fn ge(a: char, b: char) -> bool {
    a >= b
}

pub fn is_ascii_lower(c: char) -> bool {
    'a' <= c && c <= 'z'
}

#[verify::test]
pub fn test_char_cmp() {
    assert!(lt('a', 'b'));
    assert!(!lt('b', 'a'));
    assert!(!lt('a', 'a'));
    assert!(le('a', 'a'));
    assert!(gt('z', 'a'));
    assert!(ge('a', 'Z'));
    assert!(is_ascii_lower('q'));
    assert!(!is_ascii_lower('Q'));
}

#[cfg(test)]
mod tests {
    #[test]
    fn char_cmp() {
        super::test_char_cmp();
    }
}
