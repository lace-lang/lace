//! LLVM contracts for mutable fixed-Array element places.
//!
//! Monomorphic LIR separates an Array index check from the payload operations
//! that consume its result. LLVM lowering must preserve that separation:
//! `CheckArrayIndex` is the only operation that may emit a trap, while
//! selection and functional update reuse its proof without checking again.
//! Known indices remain aggregate SSA operations. A runtime payload update uses
//! one entry-allocated scratch slot because LLVM cannot dynamically replace an
//! element of an aggregate SSA value. Unit elements retain their checks while
//! erasing every payload operation.
//!
//! These contracts cross the complete source-to-native lowering boundary.
//! They deliberately inspect LLVM IR because allocation placement, guard
//! uniqueness, and payload erasure are backend behavior that an executable
//! result alone cannot distinguish.

#[path = "support/array_program.rs"]
mod array_program;
#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_ir::{MonomorphicLIRFunction, MonomorphicLIRProgram};

use array_program::monomorphic_array_program;

// ## Proven Indices Stay In SSA

#[test]
fn known_assignment_and_grouped_swap_use_functional_insertions() {
    let program = monomorphic_array_program(
        "known-array-update-code-generation-contract.lace",
        "func replace_known(\n\
             values: Array<3, Int32>, replacement: Int32) -> Array<3, Int32> {\n\
             var copy = values\n\
             copy[1] = replacement\n\
             return copy\n\
         }\n\
         func swap<T>(left: inout T, right: inout T) -> Unit {\n\
             let temporary = left\n\
             left = right\n\
             right = temporary\n\
             return\n\
         }\n\
         func swap_known(values: Array<2, Int32>) -> Array<2, Int32> {\n\
             var copy = values\n\
             swap(inout copy[0], inout copy[1])\n\
             return copy\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let replacement = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "replace_known").linkage_name(),
    );
    let swap = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "swap_known").linkage_name(),
    );

    assert_eq!(
        replacement.matches("insertvalue [3 x i32]").count(),
        1,
        "one known assignment should rebuild one exact Array element:\n{replacement}",
    );
    assert!(
        replacement
            .lines()
            .any(|line| line.contains("insertvalue [3 x i32]") && line.ends_with(", 1")),
        "the functional update should retain its proven logical ordinal:\n{replacement}",
    );
    assert_no_dynamic_array_operations(replacement, "a proven Array assignment");

    assert_eq!(
        swap.matches("insertvalue [2 x i32]").count(),
        2,
        "two disjoint outcomes should rebuild their common Array root once:\n{swap}",
    );
    for ordinal in 0..2 {
        assert!(
            swap.lines().any(|line| {
                line.contains("insertvalue [2 x i32]") && line.ends_with(&format!(", {ordinal}"))
            }),
            "the grouped writeback should replace ordinal {ordinal} exactly once:\n{swap}",
        );
    }
    assert_no_dynamic_array_operations(swap, "a grouped proven Array writeback");
    assert!(!object.is_empty());
}

// ## Runtime Checks Dominate Payload Effects

#[test]
fn dynamic_assignment_checks_before_rhs_and_uses_one_update_scratch() {
    let program = monomorphic_array_program(
        "dynamic-array-update-code-generation-contract.lace",
        "func replacement(value: Int32) -> Int32 { return value }\n\
         func replace_dynamic(\n\
             values: Array<3, Int32>, index: Int, value: Int32) -> Array<3, Int32> {\n\
             var copy = values\n\
             copy[index] = replacement(value)\n\
             return copy\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let replacement = function_named(&program, "replacement");
    let update = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "replace_dynamic").linkage_name(),
    );

    assert_runtime_guard_once(update);
    assert_eq!(
        update.matches("alloca [3 x i32]").count(),
        1,
        "one runtime update should own one reusable complete-Array scratch:\n{update}",
    );
    assert!(
        update.contains("lace.array.update"),
        "the scratch should explain that it belongs to the functional update:\n{update}",
    );
    assert_eq!(
        update.matches("store [3 x i32]").count(),
        1,
        "the original Array should enter the update scratch once:\n{update}",
    );
    assert_eq!(
        update.matches("getelementptr inbounds [3 x i32]").count(),
        1,
        "one checked index should address one replacement element:\n{update}",
    );
    assert_eq!(
        update.matches("store i32").count(),
        1,
        "one replacement should be written to the private scratch:\n{update}",
    );
    assert_eq!(
        update.matches("load [3 x i32]").count(),
        1,
        "the completed Array should leave the update scratch once:\n{update}",
    );
    assert_text_order(
        update,
        ".continue:",
        &format!("call i32 @{}(", replacement.linkage_name()),
        "the checked continuation must dominate replacement evaluation",
    );
    assert_text_order(
        update,
        &format!("call i32 @{}(", replacement.linkage_name()),
        "store [3 x i32]",
        "replacement evaluation must precede the functional update",
    );
    assert!(!object.is_empty());
}

#[test]
fn dynamic_inout_reuses_one_guard_for_read_call_and_writeback() {
    let program = monomorphic_array_program(
        "dynamic-array-inout-code-generation-contract.lace",
        "func replacement(value: Int32) -> Int32 { return value }\n\
         func replace(destination: inout Int32, value: Int32) -> Unit {\n\
             destination = value\n\
             return\n\
         }\n\
         func replace_dynamic_inout(\n\
             values: Array<3, Int32>, index: Int, value: Int32) -> Array<3, Int32> {\n\
             var copy = values\n\
             replace(inout copy[index], replacement(value))\n\
             return copy\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let replacement = function_named(&program, "replacement");
    let replace = function_named(&program, "replace");
    let update = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "replace_dynamic_inout").linkage_name(),
    );

    assert_runtime_guard_once(update);
    assert_eq!(
        update.matches("alloca [3 x i32]").count(),
        2,
        "the runtime read and functional update each need one reusable scratch:\n{update}",
    );
    assert!(
        update.contains("lace.array.selection") && update.contains("lace.array.update"),
        "scratch names should distinguish reading from rebuilding the Array:\n{update}",
    );
    assert_text_order(
        update,
        ".continue:",
        &format!("call i32 @{}(", replacement.linkage_name()),
        "the element guard must dominate every later argument",
    );
    assert_text_order(
        update,
        &format!("call i32 @{}(", replacement.linkage_name()),
        &format!("@{}(", replace.linkage_name()),
        "later arguments must finish before the direct-inout call",
    );
    assert!(!object.is_empty());
}

#[test]
fn runtime_update_inside_a_loop_allocates_before_the_backedge() {
    let program = monomorphic_array_program(
        "loop-array-update-code-generation-contract.lace",
        "func repeat(\n\
             values: Array<2, Int32>, index: Int, replacement: Int32,\n\
             running: Bool) -> Array<2, Int32> {\n\
             var copy = values\n\
             while running { copy[index] = replacement }\n\
             return copy\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let repeat =
        llvm_function_definition(&llvm_ir, function_named(&program, "repeat").linkage_name());
    let header_offset = repeat
        .find("while.0.header:")
        .unwrap_or_else(|| panic!("the source loop should retain its LLVM header:\n{repeat}"));
    let allocation_offsets = repeat
        .match_indices("alloca [2 x i32]")
        .map(|(offset, _)| offset)
        .collect::<Vec<_>>();

    assert_eq!(
        allocation_offsets.len(),
        1,
        "one repeated update should reuse one scratch slot:\n{repeat}",
    );
    assert!(
        allocation_offsets[0] < header_offset,
        "the update scratch must be allocated before entering the source loop:\n{repeat}",
    );
    assert_runtime_guard_once(repeat);
    assert!(!object.is_empty());
}

// ## Erased Payloads Retain Logical Failure

#[test]
fn unit_update_keeps_its_guard_without_manufacturing_payload_work() {
    let program = monomorphic_array_program(
        "unit-array-update-code-generation-contract.lace",
        "func replace_unit(\n\
             values: Array<3, Unit>, index: Int) -> Array<3, Unit> {\n\
             var copy = values\n\
             copy[index] = ()\n\
             return copy\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let update = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "replace_unit").linkage_name(),
    );

    assert_runtime_guard_once(update);
    for payload_operation in [
        "alloca ",
        "store ",
        "getelementptr",
        "load ",
        "extractvalue",
        "insertvalue",
    ] {
        assert!(
            !update.contains(payload_operation),
            "an erased Unit update needs no `{payload_operation}` payload operation:\n{update}",
        );
    }
    assert!(!object.is_empty());
}

// ## Backend Observation

fn assert_runtime_guard_once(definition: &str) {
    assert_eq!(
        definition.matches("@llvm.trap()").count(),
        1,
        "one checked index should produce one trap edge:\n{definition}",
    );
    for guard_operation in ["icmp slt", "icmp sge", " or i1 ", "unreachable"] {
        assert!(
            definition.contains(guard_operation),
            "a runtime check should contain `{guard_operation}`:\n{definition}",
        );
    }
}

fn assert_no_dynamic_array_operations(definition: &str, contract: &str) {
    for operation in [
        "@llvm.trap()",
        "alloca ",
        "getelementptr",
        "load ",
        "store ",
    ] {
        assert!(
            !definition.contains(operation),
            "{contract} should need no `{operation}`:\n{definition}",
        );
    }
}

fn generate_llvm_ir(program: &MonomorphicLIRProgram) -> String {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::TextualLLVMIR)
        .expect("mutable Array places should lower to textual LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm_ir) = artifact else {
        unreachable!("a textual LLVM request returned object code")
    };
    llvm_ir
}

fn generate_object(program: &MonomorphicLIRProgram) -> Vec<u8> {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::ObjectCode)
        .expect("mutable Array places should lower to host object code");
    let TargetArtifact::ObjectCode(object) = artifact else {
        unreachable!("an object-code request returned textual LLVM IR")
    };
    object
}

fn llvm_function_definition<'ir>(module: &'ir str, linkage_name: &str) -> &'ir str {
    let linkage = format!("@{linkage_name}(");
    let header = module
        .lines()
        .find(|line| line.starts_with("define ") && line.contains(&linkage))
        .unwrap_or_else(|| panic!("LLVM module should define `{linkage_name}`:\n{module}"));
    let start = module
        .find(header)
        .expect("a selected LLVM header remains in its source module");
    let definition = &module[start..];
    let end = definition
        .find("\n}\n")
        .map(|end| end + "\n}\n".len())
        .unwrap_or_else(|| panic!("LLVM definition `{linkage_name}` should close:\n{definition}"));
    &definition[..end]
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == name)
        .unwrap_or_else(|| panic!("expected one monomorphic function named `{name}`"))
}

fn assert_text_order(text: &str, first: &str, second: &str, contract: &str) {
    let first_offset = text
        .find(first)
        .unwrap_or_else(|| panic!("missing `{first}` while checking {contract}:\n{text}"));
    let second_offset = text
        .find(second)
        .unwrap_or_else(|| panic!("missing `{second}` while checking {contract}:\n{text}"));
    assert!(
        first_offset < second_offset,
        "{contract}; expected `{first}` before `{second}`:\n{text}",
    );
}
