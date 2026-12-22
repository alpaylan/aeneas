//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
//! Generic associated types whose parameters are all lifetimes, as
//! `core::str::pattern::Pattern::Searcher<'a>` (`PrePasses.erase_lifetime_gats`): the
//! translation erases their lifetimes, which turns them into associated types without
//! parameters, the clauses of which become parent clauses of their trait.
//!
//! The generic functions, which use the searchers through these clauses, are checked against
//! direct implementations on every haystack of length 4 over the bytes `{0, 1, 2}`, for every
//! pattern over the bytes `{0, 1, 2, 3}`: in Lean by the `#guard` of the `#[verify::test]`
//! functions below, and natively by `cargo test`.

/// A searcher over a haystack, as `core::str::pattern::Searcher`.
pub trait Searcher<'a> {
    /// The haystack.
    fn haystack(&self) -> &'a [u8];
    /// The position of the next match from the front, if any.
    fn next_match(&mut self) -> Option<usize>;
}

/// A searcher which also searches from the back, as `core::str::pattern::ReverseSearcher`.
pub trait ReverseSearcher<'a>: Searcher<'a> {
    /// The position of the next match from the back, if any.
    fn next_match_back(&mut self) -> Option<usize>;
}

/// A pattern, as `core::str::pattern::Pattern`: its searcher borrows the haystack.
pub trait Pattern: Sized {
    type Searcher<'a>: Searcher<'a>;
    fn into_searcher(self, haystack: &[u8]) -> Self::Searcher<'_>;
}

/// The searcher of a byte.
pub struct ByteSearcher<'a> {
    haystack: &'a [u8],
    byte: u8,
    front: usize,
    back: usize,
}

impl<'a> Searcher<'a> for ByteSearcher<'a> {
    fn haystack(&self) -> &'a [u8] {
        self.haystack
    }

    fn next_match(&mut self) -> Option<usize> {
        while self.front < self.back {
            let i = self.front;
            self.front += 1;
            if self.haystack[i] == self.byte {
                return Some(i);
            }
        }
        None
    }
}

impl<'a> ReverseSearcher<'a> for ByteSearcher<'a> {
    fn next_match_back(&mut self) -> Option<usize> {
        while self.front < self.back {
            self.back -= 1;
            if self.haystack[self.back] == self.byte {
                return Some(self.back);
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
            front: 0,
            back: haystack.len(),
        }
    }
}

/// Whether `set` contains `b`.
pub fn contains(set: &[u8], b: u8) -> bool {
    let mut i = 0;
    while i < set.len() {
        if set[i] == b {
            return true;
        }
        i += 1;
    }
    false
}

/// The searcher of the bytes of a set: it also borrows the pattern, with a lifetime of the
/// implementation.
pub struct SetSearcher<'a, 'p> {
    haystack: &'a [u8],
    set: &'p [u8],
    front: usize,
    back: usize,
}

impl<'a, 'p> Searcher<'a> for SetSearcher<'a, 'p> {
    fn haystack(&self) -> &'a [u8] {
        self.haystack
    }

    fn next_match(&mut self) -> Option<usize> {
        while self.front < self.back {
            let i = self.front;
            self.front += 1;
            if contains(self.set, self.haystack[i]) {
                return Some(i);
            }
        }
        None
    }
}

impl<'a, 'p> ReverseSearcher<'a> for SetSearcher<'a, 'p> {
    fn next_match_back(&mut self) -> Option<usize> {
        while self.front < self.back {
            self.back -= 1;
            if contains(self.set, self.haystack[self.back]) {
                return Some(self.back);
            }
        }
        None
    }
}

impl<'p> Pattern for &'p [u8] {
    type Searcher<'a> = SetSearcher<'a, 'p>;

    fn into_searcher(self, haystack: &[u8]) -> SetSearcher<'_, 'p> {
        SetSearcher {
            haystack,
            set: self,
            front: 0,
            back: haystack.len(),
        }
    }
}

/// The number of matches: a loop which borrows the searcher mutably.
pub fn count<P: Pattern>(p: P, haystack: &[u8]) -> usize {
    let mut sr = p.into_searcher(haystack);
    let mut n = 0;
    while let Some(_) = sr.next_match() {
        n += 1;
    }
    n
}

/// The first match.
pub fn first<P: Pattern>(p: P, haystack: &[u8]) -> Option<usize> {
    p.into_searcher(haystack).next_match()
}

/// The last match: uses a clause on the associated type.
pub fn last<'a, P: Pattern>(p: P, haystack: &'a [u8]) -> Option<usize>
where
    P::Searcher<'a>: ReverseSearcher<'a>,
{
    p.into_searcher(haystack).next_match_back()
}

/// Skips `k` matches.
pub fn skip<'a, S: Searcher<'a>>(sr: &mut S, k: usize) {
    let mut i = 0;
    while i < k {
        let _ = sr.next_match();
        i += 1;
    }
}

/// The match of index `k`: instantiates a type parameter with the associated type.
pub fn nth<P: Pattern>(p: P, haystack: &[u8], k: usize) -> Option<usize> {
    let mut sr = p.into_searcher(haystack);
    skip(&mut sr, k);
    sr.next_match()
}

/// The searcher: the associated type in the output of a signature.
pub fn searcher<P: Pattern>(p: P, haystack: &[u8]) -> P::Searcher<'_> {
    p.into_searcher(haystack)
}

/// The length of the haystack, read through the searcher after its first match.
pub fn haystack_len<P: Pattern>(p: P, haystack: &[u8]) -> usize {
    let mut sr = searcher(p, haystack);
    let _ = sr.next_match();
    sr.haystack().len()
}

/// The positions `i` of `haystack` with `haystack[i]` in `set`, without the traits: the
/// number of them, the first, the last and the one of index `k`.
pub fn direct_count(set: &[u8], haystack: &[u8]) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < haystack.len() {
        if contains(set, haystack[i]) {
            n += 1;
        }
        i += 1;
    }
    n
}

pub fn direct_nth(set: &[u8], haystack: &[u8], k: usize) -> Option<usize> {
    let mut seen = 0;
    let mut i = 0;
    while i < haystack.len() {
        if contains(set, haystack[i]) {
            if seen == k {
                return Some(i);
            }
            seen += 1;
        }
        i += 1;
    }
    None
}

pub fn direct_last(set: &[u8], haystack: &[u8]) -> Option<usize> {
    let mut i = haystack.len();
    while i > 0 {
        i -= 1;
        if contains(set, haystack[i]) {
            return Some(i);
        }
    }
    None
}

/// `a == b` (without `PartialEq`, which has no model for `Option`).
pub fn same(a: Option<usize>, b: Option<usize>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

/// Checks the generic functions on the pattern `p`, whose matches are the bytes of `set`,
/// against the direct implementations.
pub fn check<'a, P: Pattern + Copy>(p: P, set: &[u8], haystack: &'a [u8])
where
    P::Searcher<'a>: ReverseSearcher<'a>,
{
    assert!(count(p, haystack) == direct_count(set, haystack));
    assert!(same(first(p, haystack), direct_nth(set, haystack, 0)));
    assert!(same(last(p, haystack), direct_last(set, haystack)));
    let mut k = 0;
    while k <= haystack.len() {
        assert!(same(nth(p, haystack, k), direct_nth(set, haystack, k)));
        k += 1;
    }
    assert!(haystack_len(p, haystack) == haystack.len());
}

/// Every haystack of length 4 over the bytes `{0, 1, 2}`, with every byte of `{0, 1, 2, 3}`
/// as the pattern.
#[verify::test]
pub fn test_byte_patterns() {
    let mut h = [0u8; 4];
    let mut code = 0;
    while code < 81 {
        let mut c = code;
        let mut i = 0;
        while i < 4 {
            h[i] = (c % 3) as u8;
            c /= 3;
            i += 1;
        }
        let mut b = 0u8;
        while b < 4 {
            check(b, &[b], &h);
            b += 1;
        }
        code += 1;
    }
}

/// Every haystack of length 4 over the bytes `{0, 1, 2}`, with every set of two bytes of
/// `{0, 1, 2, 3}` as the pattern.
#[verify::test]
pub fn test_set_patterns() {
    let mut h = [0u8; 4];
    let mut code = 0;
    while code < 81 {
        let mut c = code;
        let mut i = 0;
        while i < 4 {
            h[i] = (c % 3) as u8;
            c /= 3;
            i += 1;
        }
        let mut x = 0u8;
        while x < 4 {
            let mut y = 0u8;
            while y < 4 {
                let pair = [x, y];
                let set: &[u8] = &pair;
                check(set, set, &h);
                y += 1;
            }
            x += 1;
        }
        code += 1;
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn exhaustive() {
        super::test_byte_patterns();
        super::test_set_patterns();
    }
}
