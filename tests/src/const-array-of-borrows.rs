//@ [!lean] skip
//! Constants which are arrays of borrows: the initializer returns an array
//! value containing borrows, which ends up in a region abstraction.

pub const KEYWORDS: [&[u8]; 3] = [b"AS", b"BY", b"IN"];

pub const REFS: [&u32; 2] = [&0, &1];
