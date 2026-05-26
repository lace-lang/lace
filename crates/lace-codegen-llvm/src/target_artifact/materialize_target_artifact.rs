// # Materializing Target Artifacts (`materialize_target_artifact.rs`)

// This module receives an LLVM module that has already been lowered from LIR and
// materializes the bytes of a target artifact, as requested by the caller:

/// Materialize a target artifact from an LLVM module.
///
pub(crate) fn materialize_target_artifact(
    llvm_module: &Module<'_>,
    target: Target,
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
            materialize_object_code(llvm_module, target).map(TargetArtifact::ObjectCode)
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

// The materialization operation depends on an LLVM module as input, LLVM target
// services for object code, and the crate's code-generation error type for
// failures that are not compiler invariants.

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
// Object code is inherently target-specific, so the operation
// for materializing object code requires the desired target as input,
// in addition to the LLVM module:

/// Materialize object code for the given `module` and `target`.
fn materialize_object_code(
    module: &Module<'_>,
    target: Target,
) -> Result<Vec<u8>, LLVMCodeGenerationError> {
    // To materialize code for a given Lace-level `target`,
    // we map it to a corresponding LLVM target machine, and then
    // materialize object code for that target machine:
    //
    let llvm_target_machine = create_llvm_target_machine(target)?;
    materialize_object_code_for_target_machine(module, &llvm_target_machine)
}

// Materializing code for a Lace-level `Target` reduces to materializing
// code for an LLVM `TargetMachine`:

fn materialize_object_code_for_target_machine(
    module: &Module<'_>,
    target_machine: &TargetMachine,
) -> Result<Vec<u8>, LLVMCodeGenerationError> {
    // We start by configuring the LLVM module for the chosen target
    // machine. Note that this step manipulates the LLVM module in-place,
    // despite the fact that it is being passed into this function by
    // a non-mutable reference. This hidden side-effect is undesirable,
    // and is a good candidate for refactoring:
    //
    configure_module_for_target_machine(module, target_machine);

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
