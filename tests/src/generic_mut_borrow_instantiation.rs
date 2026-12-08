//@ [!lean] skip
//@ [lean] known-failure
//! A function translated from its body is translated once, for every instantiation of its type
//! parameters: `unwrap` below becomes `Option T → Result T`. Called with `T := &mut u32`, the
//! caller expects it to also return the backward function of the borrow, which it does not: the
//! translation was ill-typed (`let (i, unwrap_back) ← unwrap o1`). Aeneas now rejects the call.
//! `core`'s `Option::insert` (`self.as_mut().unwrap_unchecked()`) has this shape.

pub fn unwrap<T>(o: Option<T>) -> T {
    match o {
        Some(x) => x,
        None => panic!(),
    }
}

pub fn as_mut<T>(o: &mut Option<T>) -> Option<&mut T> {
    match o {
        Some(x) => Some(x),
        None => None,
    }
}

pub fn get(o: &mut Option<u32>) -> &mut u32 {
    unwrap(as_mut(o))
}
