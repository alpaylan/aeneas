//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! Definitions of the crate which capture the type `Unit` of the Lean prelude,
//! which we print for `()`.
//!
//! A type of the crate named `Unit` shadows the prelude's `Unit` in the whole
//! namespace of the crate, and a variant `Value.Unit` shadows it in the body of
//! `Value.check`: we must print `()`'s type as `_root_.Unit`.

pub enum Unit {
    Day,
    Hour,
}

pub fn hours(u: Unit) -> u32 {
    match u {
        Unit::Day => 24,
        Unit::Hour => 1,
    }
}

pub fn check(x: u32) {
    assert!(x < 10);
}

pub mod m {
    pub struct Unit;

    pub fn get() -> Unit {
        Unit
    }
}

pub enum Value {
    Unit,
    Int(u32),
}

impl Value {
    pub fn check(&self) {
        match self {
            Value::Unit => (),
            Value::Int(x) => assert!(*x < 10),
        }
    }
}

#[verify::test]
pub fn test_unit() {
    assert!(hours(Unit::Day) == 24);
    assert!(hours(Unit::Hour) == 1);
    check(3);
    let _ = m::get();
    Value::Unit.check();
    Value::Int(3).check();
}

#[cfg(test)]
mod tests {
    #[test]
    fn lean_unit_capture() {
        super::test_unit()
    }
}
