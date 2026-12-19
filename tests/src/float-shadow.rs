//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]
// A crate may define a type named like a float type: inside `mod fl`, the
// Lean name `F64` is `fl.F64`, so the float type is printed `Std.F64`, as the
// integer types are printed `Std.U32`.

pub mod fl {
    #[derive(Clone, Copy)]
    pub struct F64 {
        pub bits: u64,
    }

    pub fn to_float(x: F64) -> f64 {
        f64::from_bits(x.bits)
    }

    pub fn of_float(x: f64) -> F64 {
        F64 { bits: x.to_bits() }
    }

    pub fn add(x: F64, y: F64) -> F64 {
        of_float(to_float(x) + to_float(y))
    }
}

#[verify::test]
fn test_shadow() {
    let one = fl::of_float(1.0);
    assert!(fl::to_float(fl::add(one, one)) == 2.0);
}
