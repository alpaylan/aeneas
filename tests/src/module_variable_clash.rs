//@ [!lean] skip
//@ [lean] subdir=ModuleVariableClash
#![feature(register_tool)]
#![register_tool(verify)]
//! Local variables which have the name of a module: in Lean, if a variable
//! `span` is in scope, `span.days` is resolved as a field notation on the
//! variable, so the variables must be renamed.

pub mod span {
    #[derive(Clone, Copy)]
    pub struct Span {
        pub days: i32,
    }

    pub fn days(s: Span) -> i32 {
        s.days
    }
}

pub mod unit {
    pub fn one() -> u32 {
        1
    }
}

use span::Span;

pub fn total(span: Span, unit: u32) -> i32 {
    span::days(span) + (unit as i32) + (unit::one() as i32)
}

#[verify::test]
pub fn test_module_variable_clash() {
    assert!(total(Span { days: 3 }, 2) == 6);
}

#[cfg(test)]
mod tests {
    #[test]
    fn module_variable_clash() {
        super::test_module_variable_clash();
    }
}
