//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! Definitions of the crate which capture the types `Char` and `Bool` of the
//! Lean prelude.
//!
//! In the body of a definition named `Token.get`, Lean resolves `Char` to the
//! constructor `Token.Char` before the type `Char` of the prelude: we must
//! print the types as `_root_.Char` and `_root_.Bool`.

pub enum Token {
    Char(char),
    Bool(bool),
    Word(u32),
}

impl Token {
    pub fn get_char(&self) -> Option<char> {
        match self {
            Token::Char(c) => Some(*c),
            _ => None,
        }
    }

    pub fn is_bool(&self) -> bool {
        match self {
            Token::Bool(_) => true,
            _ => false,
        }
    }
}

#[verify::test]
pub fn test_token() {
    assert!(Token::Char('a').get_char().is_some());
    assert!(Token::Word(0).get_char().is_none());
    assert!(Token::Bool(false).is_bool());
    assert!(!Token::Word(0).is_bool());
}

#[cfg(test)]
mod tests {
    #[test]
    fn lean_prelude_types_capture() {
        super::test_token()
    }
}
