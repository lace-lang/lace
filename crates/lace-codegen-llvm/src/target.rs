// # Host Object Code
//
// Object-code emission is the target-specific tail of LLVM backend work. LIR
// and LIR-to-LLVM-IR translation do not know the host target triple, data
// layout, CPU name, or CPU feature string. This module asks LLVM for that target
// environment and uses it only after an LLVM module has already been translated.

// ## Dependencies
//
// Host object emission depends on LLVM modules, LLVM target-machine services,
// the optimization-level enum required by target construction, generated-IR
// verification, and backend error classification.

use inkwell::module::Module;
use inkwell::targets::{
    CodeModel, FileType, InitializationConfig, RelocMode, Target, TargetMachine,
};
use inkwell::OptimizationLevel;

use crate::{llvm_ir, LLVMBackendError};

pub(super) fn emit_host_object_code(module: &Module<'_>) -> Result<Vec<u8>, LLVMBackendError> {
    let target_machine = get_target_machine_for_host()?;

    // Object code is target-specific, so the translated module receives the
    // selected target triple and data layout immediately before verification and
    // object writing. Translation itself stays target-independent.
    //
    module.set_triple(&target_machine.get_triple());
    module.set_data_layout(&target_machine.get_target_data().get_data_layout());
    llvm_ir::verify_generated_llvm_module(module);

    let object = target_machine
        .write_to_memory_buffer(module, FileType::Object)
        .map_err(|message| {
            LLVMBackendError::llvm_failure(format!(
                "LLVM object emission failed: {}",
                message.to_string()
            ))
        })?;

    Ok(object.as_slice().to_vec())
}

fn get_target_machine_for_host() -> Result<TargetMachine, LLVMBackendError> {
    // LLVM target lookup depends on a process-global target registry. Native
    // initialization registers the backend for the machine running this
    // compiler process.
    //
    Target::initialize_native(&InitializationConfig::default()).map_err(|message| {
        LLVMBackendError::target_unavailable(format!(
            "failed to initialize native LLVM target: {message}"
        ))
    })?;

    // The host triple selects the object-file format and ABI. CPU and feature
    // strings then specialize code emission for the actual host processor.
    //
    let target_triple = TargetMachine::get_default_triple();
    let target = Target::from_triple(&target_triple).map_err(|message| {
        LLVMBackendError::target_unavailable(format!(
            "failed to find LLVM target for host triple: {}",
            message.to_string()
        ))
    })?;
    let cpu = TargetMachine::get_host_cpu_name().to_string();
    let features = TargetMachine::get_host_cpu_features().to_string();

    target
        .create_target_machine(
            &target_triple,
            &cpu,
            &features,
            OptimizationLevel::None,
            RelocMode::PIC,
            CodeModel::Default,
        )
        .ok_or_else(|| {
            LLVMBackendError::target_unavailable(
                "failed to create LLVM target machine for host target",
            )
        })
}
