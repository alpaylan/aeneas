//@ [!lean] skip
//@ [lean] known-failure
//! The translation erases the lifetimes of the generic associated types whose parameters are all
//! lifetimes (see `lifetime_gats.rs`). Calling `searcher` below with `P := u8` instantiates its
//! output type to `<u8 as Pattern>::Searcher`, which would have to be replaced with its value in
//! the implementation, `ByteSearcher<'a>`: Aeneas doesn't do it (Charon does it for the types of
//! the crate, not for the instantiations of signatures), and the lifetime `'a` of the value was
//! erased. Aeneas rejects the call.

pub trait Searcher<'a> {
    fn next_match(&mut self) -> Option<usize>;
}

pub trait Pattern: Sized {
    type Searcher<'a>: Searcher<'a>;
    fn into_searcher(self, haystack: &[u8]) -> Self::Searcher<'_>;
}

pub struct ByteSearcher<'a> {
    haystack: &'a [u8],
    byte: u8,
    pos: usize,
}

impl<'a> Searcher<'a> for ByteSearcher<'a> {
    fn next_match(&mut self) -> Option<usize> {
        while self.pos < self.haystack.len() {
            let i = self.pos;
            self.pos += 1;
            if self.haystack[i] == self.byte {
                return Some(i);
            }
        }
        None
    }
}

impl Pattern for u8 {
    type Searcher<'a> = ByteSearcher<'a>;
    fn into_searcher(self, haystack: &[u8]) -> ByteSearcher<'_> {
        ByteSearcher {
            haystack,
            byte: self,
            pos: 0,
        }
    }
}

pub fn searcher<P: Pattern>(p: P, haystack: &[u8]) -> P::Searcher<'_> {
    p.into_searcher(haystack)
}

pub fn first_zero(haystack: &[u8]) -> Option<usize> {
    searcher(0u8, haystack).next_match()
}
