//@ [!lean] skip
//@ [lean] known-failure
//! `Hash` has a model in the library, which fixes the parameters of its method `hash`: an
//! implementation of `hash` can not take the size of `H` as an argument.

use std::hash::{Hash, Hasher};

pub struct Tag;

impl Hash for Tag {
    fn hash<H: Hasher>(&self, _state: &mut H) {
        let _ = std::mem::size_of::<H>();
    }
}
