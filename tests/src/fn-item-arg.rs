//@ [!lean] skip
//! A constructor used as a function: the type of the `FnOnce` method takes
//! a function as its first argument, which must be parenthesized.

pub fn wrap_all(x: Option<u32>) -> Option<Option<u32>> {
    x.map(Some)
}
