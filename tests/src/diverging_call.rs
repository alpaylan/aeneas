//@ [!lean] skip
//@ [lean] subdir=DivergingCall
#![feature(register_tool)]
#![register_tool(verify)]
//! A call to a function returning `!` has no successor in MIR: Charon makes it the last
//! statement of its block, and the path used to reach the end of the body without a `return`
//! (`Option::unwrap` calls `unwrap_failed() -> !` this way). The interpreter ends such paths
//! with a panic after the call (`InterpStatements.end_diverging_paths`).

fn abort_with(x: u32) -> ! {
    if x > 0 {
        panic!("positive")
    } else {
        panic!("zero")
    }
}

pub fn unwrap_or_fail(o: Option<u32>) -> u32 {
    match o {
        Some(v) => v,
        None => abort_with(1),
    }
}

/// The diverging call in the middle of a block, after other statements.
pub fn checked_double(x: u32) -> u32 {
    if x > 1000 {
        let y = x + 1;
        abort_with(y)
    }
    x * 2
}

#[verify::test]
pub fn test_diverging_call() {
    assert!(unwrap_or_fail(Some(3)) == 3);
    assert!(checked_double(21) == 42);
}

#[cfg(test)]
mod tests {
    #[test]
    fn diverging_call() {
        super::test_diverging_call();
    }

    #[test]
    #[should_panic]
    fn diverging_call_panics() {
        super::unwrap_or_fail(None);
    }
}
