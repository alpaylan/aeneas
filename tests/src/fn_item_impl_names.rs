//@ [!lean] skip
//! The implementations of the `Fn` traits for a function item are named after the function.
//!
//! Charon gives each function item used as a value its implementations of `FnOnce` (and
//! `FnMut`, `Fn`). Their names were derived from the implemented trait only, so the
//! implementations for two function items with the same signature (here `is_zero` and
//! `is_one`, or `Ordering::is_lt` and `Ordering::is_le` in core) clashed.

fn apply<F: FnOnce(u8) -> bool>(g: F, x: u8) -> bool {
    g(x)
}

fn is_zero(x: u8) -> bool {
    x == 0
}

fn is_one(x: u8) -> bool {
    x == 1
}

pub fn zero_or_one(x: u8) -> bool {
    apply(is_zero, x) || apply(is_one, x)
}
