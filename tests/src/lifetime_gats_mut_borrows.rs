//@ [!lean] skip
//@ [lean] known-failure
//! The translation erases the lifetimes of the generic associated types whose parameters are all
//! lifetimes (see `lifetime_gats.rs`), and the generic code treats their values like the values
//! of the type parameters, which don't contain mutable borrows: `bump` below is translated with no
//! backward function for the borrow which `lend` returns. A trait implementation whose associated
//! type contains mutable borrows (a lending iterator, for instance) would make this translation
//! wrong: Aeneas rejects it.

pub trait Lend {
    type Item<'a>
    where
        Self: 'a;
    fn lend(&mut self) -> Self::Item<'_>;
}

pub struct Counter {
    n: u32,
}

impl Lend for Counter {
    type Item<'a> = &'a mut u32;
    fn lend(&mut self) -> &mut u32 {
        &mut self.n
    }
}

pub fn bump<L: Lend>(l: &mut L) -> L::Item<'_> {
    l.lend()
}
