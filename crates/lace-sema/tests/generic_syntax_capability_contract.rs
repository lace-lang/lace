//! Semantic capability boundaries for newly accepted generic syntax.
//!
//! Explicit and inferred generic calls have their own source-to-specialization
//! contracts. These tests retain the adjacent boundary that remains
//! deliberately unsupported: generic applications in type annotations.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_sema::check_module;

#[test]
fn compound_annotation_is_rejected_at_its_semantic_capability_boundary() {
    let module = parse_module("func first(value: Array<3, Int32>) -> Int32 { return 0 }\n");
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("specialized types are not checked yet");

    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "generic applications in type annotations are not implemented yet"
    );
    assert_eq!(
        error.diagnostics()[0].primary().message(),
        "generic applications in type annotations remain a later capability"
    );
}

#[test]
fn direct_generic_call_reaches_candidate_local_inference() {
    let module = parse_module(
        "func identity<T>(value: T) -> T { return value }\n\
         func main() -> Int32 { return identity(0) }\n",
    );
    check_module(module.kernel_input(), module.module())
        .expect("the expected result should infer identity<Int32>");
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
}
