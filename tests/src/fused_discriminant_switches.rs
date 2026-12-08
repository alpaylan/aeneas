//@ [!lean] skip
//@ [lean] subdir=FusedDiscriminantSwitches
//@ charon-args=--mir=elaborated
//! Methods taking an enum by value and moving a field out in some cases only: the drop
//! elaboration of rustc (the MIR of the dependencies, such as `core`, is elaborated) tests the
//! variant again to drop what is left (the drop flag of the
//! enum), after the paths of the first `match` join. On the joined path the enum is `⊥` (its
//! field moved out on one path), so the interpreter can not read its discriminant: the pre-pass
//! `PrePasses.fuse_discriminant_switches` moves the second test into the branches of the first.

pub enum Either<A, B> {
    Left(A),
    Right(B),
}

/// The pattern of `Result::ok`: the second test is right after the first.
pub fn left<A, B>(e: Either<A, B>) -> Option<A> {
    match e {
        Either::Left(a) => Some(a),
        Either::Right(_) => None,
    }
}

/// The pattern of `Result::unwrap_or`: a conditional drop sits between the two tests.
pub fn left_or<A, B>(e: Either<A, B>, default: A) -> A {
    match e {
        Either::Left(a) => a,
        Either::Right(_) => default,
    }
}

/// The pattern of `Option::zip`: nested tests on two places, each tested again.
pub fn both<A, B>(x: Option<A>, y: Option<B>) -> Option<(A, B)> {
    match (x, y) {
        (Some(a), Some(b)) => Some((a, b)),
        _ => None,
    }
}

/// A fallback branch which stands for two variants of the second test.
pub enum Three<A> {
    One(A),
    Two(A),
    Three(A),
}

pub fn first<A>(t: Three<A>) -> Option<A> {
    match t {
        Three::One(a) => Some(a),
        _ => None,
    }
}

pub fn use_them(e: Either<u32, u64>, x: Option<u8>, y: Option<u16>) -> u32 {
    let a = left_or(e, 7);
    match both(x, y) {
        Some((p, q)) => a + p as u32 + q as u32,
        None => a,
    }
}
