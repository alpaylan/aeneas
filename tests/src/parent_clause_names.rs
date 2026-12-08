//@ [!lean] skip
//@ [lean] subdir=ParentClauseNames
#![feature(register_tool)]
#![register_tool(verify)]
//! Two parent clauses of a trait named after the same trait (`Copy` for `Self` and for the
//! associated type, as in `core::num::nonzero::ZeroablePrimitive`) used to get the same field
//! name in the Lean structure. They are now made distinct (`...Inst`, `...Inst1`).

pub trait Zeroable: Copy {
    type Inner: Copy;
    fn inner(self) -> Self::Inner;
}

impl Zeroable for u32 {
    type Inner = u32;
    fn inner(self) -> u32 {
        self
    }
}

pub fn get<T: Zeroable>(x: T) -> T::Inner {
    x.inner()
}

pub fn get_u32(x: u32) -> u32 {
    get(x)
}

#[verify::test]
pub fn test_parent_clause_names() {
    assert!(get_u32(5) == 5);
}

#[cfg(test)]
mod tests {
    #[test]
    fn parent_clause_names() {
        super::test_parent_clause_names();
    }
}
