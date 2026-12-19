//@ [!lean] skip
//! Function items as values, in the signatures of the callees and in the backward functions.
//!
//! A function item whose signature has no regions contains no borrows: it contributes nothing
//! to the backward functions of a callee it instantiates, and it is translated like a
//! borrow-free value (`A → Result B`) in the types of the declarations. This is how core's
//! `PartialOrd` default methods pass `Ordering::is_lt` to `default_chaining_impl`, which
//! `(lo..=hi).contains(&n)` reaches.

fn f<F: FnOnce(u8) -> bool>(x: &u8, g: F) -> bool {
    g(*x)
}

fn is_zero(x: u8) -> bool {
    x == 0
}

fn is_one(x: u8) -> bool {
    x == 1
}

/// The callee has a region (the one of `x`), and the instantiated signature contains the
/// type of the function item
pub fn use_f(x: &u8) -> bool {
    f(x, is_zero)
}

/// Two function items with the same signature: their `FnOnce` implementations get distinct
/// names
pub fn use_f_twice(x: &u8) -> bool {
    f(x, is_zero) || f(x, is_one)
}

/// The callee has a backward function (for `x`)
fn incr_then<F: FnOnce(u8) -> bool>(x: &mut u8, g: F) -> bool {
    *x = x.wrapping_add(1);
    g(*x)
}

pub fn use_incr_then(x: &mut u8) -> bool {
    incr_then(x, is_zero)
}

fn call<F: FnOnce(u8) -> bool>(g: F, x: u8) -> bool {
    g(x)
}

/// The state of the closure has a field whose type is the type of a function item
pub fn capture(x: u8) -> bool {
    let g = is_zero;
    call(move |y| g(y), x)
}
