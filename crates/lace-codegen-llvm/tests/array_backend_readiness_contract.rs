//! Structured LLVM cardinality boundary for fixed-array physical lowering.
//!
//! Compact Array counts use target `Int`, whose language range can exceed the
//! unsigned 32-bit count admitted by this adapter's current Inkwell API. Such
//! executable shapes must produce one stable `UnsupportedLIR` result before
//! LLVM state is allocated. A descriptor retained only as metadata remains
//! inert and must not block an otherwise scalar program.

#[path = "support/array_program.rs"]
mod array_program;
#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use array_program::monomorphic_array_program;
use lace_codegen_llvm::{
    generate_target_artifact_with_llvm, LLVMCodeGenerationErrorKind, TargetArtifactFormat,
};

#[test]
fn counts_beyond_the_current_adapter_capacity_fail_at_one_structured_preflight() {
    let program = monomorphic_array_program(
        "oversized-array-backend-readiness.lace",
        "func relay(value: Array<4294967296, Unit>) -> Array<4294967296, Unit> {\n\
             return value\n\
         }\n",
    );
    let error = generate_target_artifact_with_llvm(&program, TargetArtifactFormat::TextualLLVMIR)
        .expect_err("the adapter's u32 array-count boundary should be checked structurally");
    assert_eq!(error.kind(), LLVMCodeGenerationErrorKind::UnsupportedLIR);
    assert_eq!(
        error.to_string(),
        "fixed Array count 4294967296 exceeds the current LLVM adapter capacity 4294967295",
    );
}

#[test]
fn a_valid_known_index_does_not_preempt_the_backend_count_boundary() {
    let program = monomorphic_array_program(
        "oversized-known-index-backend-readiness.lace",
        "func first(value: Array<4294967296, Unit>) -> Unit {\n\
             return value[0]\n\
         }\n",
    );
    let error = generate_target_artifact_with_llvm(&program, TargetArtifactFormat::TextualLLVMIR)
        .expect_err("adapter readiness must reject the Array before converting its known ordinal");

    assert_eq!(error.kind(), LLVMCodeGenerationErrorKind::UnsupportedLIR);
    assert_eq!(
        error.to_string(),
        "fixed Array count 4294967296 exceeds the current LLVM adapter capacity 4294967295",
    );
}

#[test]
fn a_zero_array_does_not_realize_an_oversized_array_element() {
    let program = monomorphic_array_program(
        "zero-outer-array-backend-readiness.lace",
        "func empty() -> Array<0, Array<4294967296, Unit>> { return [] }\n",
    );
    let outer = program
        .array_types()
        .iter()
        .find(|array| array.count() == 0)
        .expect("the runtime zero Array should be sealed");
    let inner = program
        .array_types()
        .iter()
        .find(|array| array.count() == 4_294_967_296)
        .expect("the oversized logical element identity should be retained");
    assert!(outer.requires_runtime_layout());
    assert!(!outer.requires_element_runtime_layout());
    assert!(
        !inner.requires_runtime_layout(),
        "the oversized inner Array is metadata, not a physical dependency",
    );
    generate_target_artifact_with_llvm(&program, TargetArtifactFormat::TextualLLVMIR)
        .expect("a zero Array must not ask the adapter to realize its element layout");
}

#[test]
fn metadata_only_array_descriptors_do_not_claim_runtime_layout() {
    let program = monomorphic_array_program(
        "metadata-only-array-backend-readiness.lace",
        "enum Never {}\n\
         enum Choice { case None; case Impossible(Array<2, Never>) }\n\
         func ignore(value: Choice) -> Int32 { return 0 }\n\
         func main() -> Int32 { return ignore(Choice.None()) }\n",
    );
    assert!(program
        .array_types()
        .iter()
        .all(|array| !array.requires_runtime_layout()));
    generate_target_artifact_with_llvm(&program, TargetArtifactFormat::TextualLLVMIR)
        .expect("metadata-only Array identity requires no LLVM carrier");
}
