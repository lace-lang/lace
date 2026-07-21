//! Public contract for compiler-neutral target names.
//!
//! A target name crosses request and diagnostic boundaries, so its stable
//! spelling belongs to the leaf identity vocabulary. This test deliberately
//! does not assert a target triple, data layout, or any ABI fact: those are not
//! properties of `lace_target::Target`.
//!

use lace_target::Target;

#[test]
fn host_has_a_stable_compiler_neutral_name() {
    assert_eq!(Target::Host.name(), "host");
}
