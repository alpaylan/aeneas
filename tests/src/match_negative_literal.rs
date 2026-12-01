//@ [!lean] skip
//@ [lean] subdir=MatchNegativeLiteral
#![feature(register_tool)]
#![register_tool(verify)]
//! Matches over signed integers which mix negative and non-negative literal
//! patterns.

pub fn match_i64(x: i64) -> u32 {
    match x {
        2 => 1,
        -2 => 2,
        _ => 0,
    }
}

pub fn match_i8(x: i8) -> i8 {
    match x {
        -128 => 0,
        -1 => 1,
        0 => 2,
        1 => 3,
        127 => 4,
        _ => 5,
    }
}

pub fn match_i32_negative_only(x: i32) -> bool {
    match x {
        -1 => true,
        _ => false,
    }
}

#[verify::test]
pub fn test_match_negative_literal() {
    assert!(match_i64(2) == 1);
    assert!(match_i64(-2) == 2);
    assert!(match_i64(5) == 0);
    assert!(match_i8(-128) == 0);
    assert!(match_i8(-1) == 1);
    assert!(match_i8(0) == 2);
    assert!(match_i8(1) == 3);
    assert!(match_i8(127) == 4);
    assert!(match_i8(-2) == 5);
    assert!(match_i32_negative_only(-1));
    assert!(!match_i32_negative_only(1));
}

#[cfg(test)]
mod tests {
    #[test]
    fn match_negative_literal() {
        super::test_match_negative_literal();
    }
}
