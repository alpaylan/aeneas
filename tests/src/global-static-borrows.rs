//@ [!lean] skip
//! Globals whose type contains `'static` borrows, and promoted constants
//! (whose type contains erased regions).

pub static NAMES: &[&str] = &["A", "B"];

pub fn names_len() -> usize {
    NAMES.len()
}

pub fn first_name() -> &'static str {
    NAMES[0]
}

pub const PAIR: (&u32, &u32) = (&0, &1);

pub fn pair_fst() -> &'static u32 {
    PAIR.0
}

/// Uses a promoted constant: `&PAIR`.
pub fn pair_ref() -> u32 {
    let p: &(&u32, &u32) = &PAIR;
    *p.0 + *p.1
}
