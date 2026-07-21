// # Materializing Target Artifacts (`materialize_target_artifact.rs`)

// This module receives an LLVM module that has already been lowered from LIR,
// configures it for the selected target, and materializes the requested textual
// or binary artifact representation:

/// Materialize a target artifact from an LLVM module.
///
pub(crate) fn materialize_target_artifact(
    llvm_module: &Module<'_>,
    target: Target,
    format: TargetArtifactFormat,
) -> Result<TargetArtifact, LLVMCodeGenerationError> {
    // Resolve the selected Lace target exactly once for this artifact request.
    // Both textual IR and object code must describe the same LLVM target
    // machine, even though only object emission asks that machine to produce
    // native bytes.
    let llvm_target_machine = create_llvm_target_machine(target)?;
    configure_module_for_target_machine(llvm_module, &llvm_target_machine);

    // As a sanity check, we verify the LLVM module before proceeding
    // with materialization.
    //
    verify_llvm_module(llvm_module);

    // The approach to materialization depends greatly on the requested format,
    // so we proceed by cases:
    //
    match format {
        TargetArtifactFormat::TextualLLVMIR => {
            let llvm_ir = materialize_textual_llvm_ir(llvm_module);

            Ok(TargetArtifact::TextualLLVMIR(llvm_ir))
        }
        TargetArtifactFormat::ObjectCode => {
            materialize_object_code_for_target_machine(llvm_module, &llvm_target_machine)
                .map(TargetArtifact::ObjectCode)
        }
    }
}

fn verify_llvm_module(module: &Module<'_>) {
    // TODO: Hi agent. Why in the world is the verification failure
    // being handled via a panic! here, rather than by just having
    // `materialize_target_artifact` calling `module.verify()` directly
    // and returning an error `Result` if verification fails?

    if let Err(message) = module.verify() {
        panic!(
            "internal compiler error: generated LLVM IR failed verification: {}",
            message.to_string()
        );
    }
}

// Every materialization operation depends on an LLVM module, LLVM target
// services for resolving and installing the selected target, and the crate's
// code-generation error type for failures that are not compiler invariants.

use inkwell::module::Module;
use inkwell::targets::{FileType, TargetMachine};

use crate::LLVMCodeGenerationError;

use super::target::create_llvm_target_machine;
use super::{Target, TargetArtifact, TargetArtifactFormat};

// ## Textual LLVM IR
//
// LLVM IR can represent code for many different targets, but a given LLVM module
// typically holds code for a particular target. It is thus a target-independent
// format in principle, but a target-specific format in practice.
//
// Materializing textual LLVM IR really just amounts to printing it:

fn materialize_textual_llvm_ir(llvm_module: &Module<'_>) -> String {
    llvm_module.print_to_string().to_string()
}

// ## Object Code
//
// Object code is inherently target-specific. Target identity has already been
// resolved and installed on the module before format dispatch, so this path
// consumes the same LLVM target machine as textual materialization.

fn materialize_object_code_for_target_machine(
    module: &Module<'_>,
    target_machine: &TargetMachine,
) -> Result<Vec<u8>, LLVMCodeGenerationError> {
    // Materialization of object code is then just a matter of using
    // the LLVM target machine to write the module to a memory buffer,
    // in the format of an object code file.
    //
    // Note that despite what the flow of an expression like
    // `target_machine.write_to_memory_buffer(...)` might suggest,
    // this operation does not write the *target machine*, but rather
    // the module passed as an argument. This poor naming choice is outside
    // of our control, but worth pointing out to avoid confusion when
    // reading the code.
    //
    let object = target_machine
        .write_to_memory_buffer(module, FileType::Object)
        .map_err(|message| {
            LLVMCodeGenerationError::llvm_failure(format!(
                "LLVM object materialization failed: {}",
                message.to_string()
            ))
        })?;

    Ok(object.as_slice().to_vec())
}

fn configure_module_for_target_machine(module: &Module<'_>, target_machine: &TargetMachine) {
    // In order for an LLVM module to be suitable for generating code for a particular
    // target machine, it needs to be configured with a target triple and data layout.
    //
    // Note that this code is a candidate for refactoring, since it would be preferable to
    // bind an LLVM module to a chosen target at creation time, rather than as part of
    // the materialization process.

    module.set_triple(&target_machine.get_triple());
    module.set_data_layout(&target_machine.get_target_data().get_data_layout());
}

#[cfg(test)]
mod tests {
    use inkwell::context::Context;

    use super::*;

    #[test]
    fn host_identity_configures_textual_and_object_artifacts_through_the_same_adapter_contract() {
        let context = Context::create();
        let textual_module = context.create_module("textual-target-contract");
        let textual = materialize_target_artifact(
            &textual_module,
            Target::Host,
            TargetArtifactFormat::TextualLLVMIR,
        )
        .expect("the LLVM build used by backend tests should support its host");
        let TargetArtifact::TextualLLVMIR(textual) = textual else {
            panic!("the textual request should return textual LLVM IR");
        };
        let expected_triple = TargetMachine::get_default_triple();
        let expected_triple = expected_triple.as_str().to_string_lossy();

        // Only target metadata is contractual here. The complete debug IR dump
        // remains free to change with LLVM and backend implementation details.
        assert!(
            textual.contains(&format!("target triple = \"{expected_triple}\"")),
            "textual LLVM IR should record the selected host target"
        );
        assert!(
            textual
                .lines()
                .any(|line| line.starts_with("target datalayout = \"")
                    && line != "target datalayout = \"\""),
            "textual LLVM IR should record the selected host data layout"
        );

        let object_module = context.create_module("object-target-contract");
        let object = materialize_target_artifact(
            &object_module,
            Target::Host,
            TargetArtifactFormat::ObjectCode,
        )
        .expect("the same host adapter should support object materialization");
        let TargetArtifact::ObjectCode(object) = object else {
            panic!("the object request should return object bytes");
        };

        assert!(!object.is_empty());
    }
}
