// # Materializing Target Artifacts (`materialize_target_artifact.rs`)

// This module receives an LLVM module already configured and lowered through
// the request's single backend target adapter. It verifies that module and
// materializes the requested textual or binary representation with the exact
// target machine that supplied its data layout:

/// Materialize a target artifact from an LLVM module.
///
pub(crate) fn materialize_target_artifact(
    llvm_module: &Module<'_>,
    llvm_target_machine: &TargetMachine,
    format: TargetArtifactFormat,
) -> Result<TargetArtifact, LLVMCodeGenerationError> {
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
            materialize_object_code_for_target_machine(llvm_module, llvm_target_machine)
                .map(TargetArtifact::ObjectCode)
        }
    }
}

fn verify_llvm_module(module: &Module<'_>) {
    // Sealed LIR plus complete private lowering must always form valid LLVM IR.
    // Verification failure therefore reports an internal compiler invariant,
    // not an unsupported source program or unavailable target environment.
    if let Err(message) = module.verify() {
        panic!(
            "internal compiler error: generated LLVM IR failed verification: {}",
            message.to_string()
        );
    }
}

// Every materialization operation depends on an already-configured LLVM module,
// its request-owned target machine for object emission, and the crate's error
// type for failures that are not compiler invariants.

use inkwell::module::Module;
use inkwell::targets::{FileType, TargetMachine};

use crate::LLVMCodeGenerationError;

use super::{TargetArtifact, TargetArtifactFormat};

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

#[cfg(test)]
mod tests {
    use inkwell::context::Context;
    use lace_target::{resolve_target, Target};

    use super::*;
    use crate::backend_target::LLVMBackendTarget;

    #[test]
    fn host_identity_configures_textual_and_object_artifacts_through_the_same_adapter_contract() {
        let context = Context::create();
        let target = LLVMBackendTarget::new(&context, resolve_target(Target::Host))
            .expect("the LLVM build used by backend tests should support its host");
        let textual_module = context.create_module("textual-target-contract");
        target.configure_module(&textual_module);
        let textual = materialize_target_artifact(
            &textual_module,
            target.target_machine(),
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
        target.configure_module(&object_module);
        let object = materialize_target_artifact(
            &object_module,
            target.target_machine(),
            TargetArtifactFormat::ObjectCode,
        )
        .expect("the same host adapter should support object materialization");
        let TargetArtifact::ObjectCode(object) = object else {
            panic!("the object request should return object bytes");
        };

        assert!(!object.is_empty());
    }
}
