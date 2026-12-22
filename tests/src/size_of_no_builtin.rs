//@ [!lean] skip
//@ [lean] aeneas-args=-no-builtin core::*
//! `size_of` without its model: it becomes an external function of the size of `T`, and not of `T`
//! alone, so that one can define it. The trait `Sized` keeps its model, as there is no source to
//! translate instead.

pub fn size<T>() -> usize {
    std::mem::size_of::<T>()
}

pub fn size_u16() -> usize {
    size::<u16>()
}
