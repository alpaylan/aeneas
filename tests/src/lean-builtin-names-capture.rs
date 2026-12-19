//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! Definitions of the crate which capture the names of the Aeneas library: the
//! type `Result`, its constructors `ok` and `fail`, and the error `panic`.
//!
//! In the body of a definition named `Outcome.checked`, Lean resolves `ok` to
//! the method `Outcome.ok` before the constructor `Result.ok` of the library
//! (and in the body of `wrap.Result.get`, `Result` to the structure
//! `wrap.Result`): we must print them as `Aeneas.Std.Result.ok`,
//! `Aeneas.Std.Result`, etc. The core library, extracted with `-no-builtin`,
//! has `core.result.Result` and its method `ok`.

pub enum Outcome {
    Good(u32),
    Bad,
}

impl Outcome {
    pub fn ok(self) -> Option<u32> {
        match self {
            Outcome::Good(x) => Some(x),
            Outcome::Bad => None,
        }
    }

    pub fn fail() -> Outcome {
        Outcome::Bad
    }

    pub fn panic(self) -> u32 {
        match self {
            Outcome::Good(x) => x,
            Outcome::Bad => panic!(),
        }
    }

    pub fn checked(x: u32) -> Outcome {
        if x > 10 {
            Outcome::fail()
        } else {
            Outcome::Good(x + 1)
        }
    }
}

pub mod wrap {
    pub struct Result {
        pub v: u32,
    }

    impl Result {
        pub fn get(&self) -> u32 {
            self.v + 1
        }
    }
}

pub fn use_them(x: u32) -> u32 {
    let r = wrap::Result { v: x };
    Outcome::checked(r.get()).panic()
}
