//@ [!lean] skip
//@ [lean] aeneas-args=-loops-to-rec
#![feature(register_tool)]
#![register_tool(verify)]
//! A default method which calls a required method of `Self` (so that the instance is emitted
//! with `impl_def`) and contains a loop. With `-loops-to-rec` the loop is a `partial_fixpoint`
//! definition tagged `@[trait_default]`: `impl_def` must not unfold it, as this would expose its
//! noncomputable fixed point (`Lean.Order.fix`) in the instance.

pub trait T {
    fn get(&self) -> u32;
    fn d(&self) -> u32 {
        let mut s = self.get();
        while s < 3 {
            s += 1;
        }
        s
    }
}

impl T for u8 {
    fn get(&self) -> u32 {
        0
    }
}

impl T for u16 {
    fn get(&self) -> u32 {
        5
    }
}

#[verify::test]
pub fn test_trait_default_loop_rec() {
    assert!(7u8.d() == 3);
    assert!(7u16.d() == 5);
}
