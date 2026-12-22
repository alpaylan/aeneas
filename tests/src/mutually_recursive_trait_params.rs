//@ [lean] known-failure
//@ [!lean] skip
//@ [lean] aeneas-args=-warnings-as-errors
//! The traits below are mutually recursive through the bounds of their parameters. Aeneas reports
//! them while extracting the file: the run aborts there, and doesn't leave a truncated file (the
//! test suite checks that it produces no file besides the expected output).

pub trait T1<T: T2<Self>>: Sized {}
pub trait T2<T: T1<Self>>: Sized {}
