//@ [!lean] skip
//@ [lean] subdir=EnumNegativeDiscriminant
#![feature(register_tool)]
#![register_tool(verify)]
//! Enumerations with explicit negative discriminants.

#[repr(i8)]
#[derive(Clone, Copy)]
pub enum Sign {
    Negative = -1,
    Zero = 0,
    Positive = 1,
}

#[repr(i32)]
#[derive(Clone, Copy)]
pub enum Status {
    Failed = -4,
    BadParam = -3,
    Done = 0,
    NeedsMoreInput = 1,
}

pub fn sign_to_i8(s: Sign) -> i8 {
    s as i8
}

pub fn is_error(s: Status) -> bool {
    (s as i32) < 0
}

#[verify::test]
pub fn test_enum_negative_discriminant() {
    assert!(sign_to_i8(Sign::Negative) == -1);
    assert!(sign_to_i8(Sign::Zero) == 0);
    assert!(sign_to_i8(Sign::Positive) == 1);
    assert!(is_error(Status::Failed));
    assert!(is_error(Status::BadParam));
    assert!(!is_error(Status::Done));
    assert!(!is_error(Status::NeedsMoreInput));
}

#[cfg(test)]
mod tests {
    #[test]
    fn enum_negative_discriminant() {
        super::test_enum_negative_discriminant();
    }
}
