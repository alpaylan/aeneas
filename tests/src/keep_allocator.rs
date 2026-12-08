//@ [!lean] skip
//@ [lean] subdir=KeepAllocator
//@ charon-no-preset
//@ charon-args=--lift-associated-types=* --treat-box-as-builtin --ops-to-function-calls --index-to-function-calls --reconstruct-fallible-operations --reconstruct-asserts --reconstruct-panic-calls --reconstruct-matches --hide-marker-traits --remove-unused-self-clauses --remove-adt-clauses --unbind-item-vars --deallocate-all-locals --no-gen-tuple-structs
//@ [lean] aeneas-args=-keep-allocator
//! `-keep-allocator`: the crate is translated with the options of Charon's `aeneas` preset but
//! `--hide-allocator` (the list in `Config.aeneas_preset_options_keeping_allocator`; with
//! `--hide-allocator` added, Charon's output equals that of `--preset=aeneas` but for the preset
//! tag). The standard containers keep their allocator parameter: `Box<u32>` is
//! `Box<u32, Global>`, which the pre-pass `erase_box_global_allocator` turns back into the
//! builtin box, so the translation is the same as with the preset.

pub fn unbox(b: Box<u32>) -> u32 {
    *b
}

pub fn boxed(x: u32) -> Box<u32> {
    Box::new(x)
}

pub fn rebox(b: Box<u32>) -> Box<u32> {
    let x = unbox(b);
    boxed(x.wrapping_add(1))
}

pub fn swap_boxes(a: Box<u32>, b: Box<u32>) -> (Box<u32>, Box<u32>) {
    (b, a)
}
