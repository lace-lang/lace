// # Materializing Target Artifacts
//
// A **target artifact** is an externally consumable result of code generation.
// Textual LLVM IR stops after LIR-to-LLVM lowering and returns the generated
// module as text. **Object code** is target-specific relocatable machine code
// suitable for a linker. A **target** is the machine and ABI environment object
// code is generated for. The only target exposed today is the **host**, the
// machine running this compiler process.
//
// Target-artifact materialization consumes a translated LLVM module and produces
// the externally consumable result requested by the backend client. Textual LLVM
// IR prints the module directly. Object-code materialization first selects a
// target machine because object bytes depend on a target triple, data layout,
// CPU name, CPU feature string, and LLVM's object writer.

/// Request for a target artifact from the LLVM code generator.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TargetArtifactRequest {
    /// Textual LLVM IR for the lowered LIR modules.
    ///
    LLVMIR,
    /// Target-specific relocatable object code.
    ///
    ObjectCode { target: Target },
}

/// Target artifact produced by the LLVM code generator.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TargetArtifact {
    /// Textual LLVM IR.
    ///
    LLVMIR(String),
    /// Relocatable object-code bytes.
    ///
    ObjectCode(Vec<u8>),
}

/// Target machine and ABI environment accepted by the LLVM code generator.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Target {
    /// The machine and ABI environment running this compiler process.
    ///
    Host,
}

// ## Dependencies
//
// Materialization depends on LLVM modules, LLVM target-machine services, the
// public target-artifact request/result types, and LLVM code-generation error
// classification.

use inkwell::module::Module;
use inkwell::targets::{
    CodeModel, FileType, InitializationConfig, RelocMode, Target as LLVMTargetRegistry,
    TargetMachine,
};
use inkwell::OptimizationLevel;

use crate::LLVMCodeGenerationError;

// ## Materializing A Request
//
// A target-artifact request has exactly one materialization path. Textual LLVM
// IR verifies and prints the translated module. Host object code applies the
// host target configuration, verifies the target-specific module, and asks LLVM
// to write object bytes.

pub(super) fn materialize_target_artifact(
    target_artifact_request: TargetArtifactRequest,
    llvm_module: &Module<'_>,
) -> Result<TargetArtifact, LLVMCodeGenerationError> {
    match target_artifact_request {
        TargetArtifactRequest::LLVMIR => {
            verify_generated_llvm_module(llvm_module);

            Ok(TargetArtifact::LLVMIR(
                llvm_module.print_to_string().to_string(),
            ))
        }
        TargetArtifactRequest::ObjectCode {
            target: Target::Host,
        } => materialize_host_object_code(llvm_module).map(TargetArtifact::ObjectCode),
    }
}

fn verify_generated_llvm_module(module: &Module<'_>) {
    if let Err(message) = module.verify() {
        panic!(
            "internal compiler error: generated LLVM IR failed verification: {}",
            message.to_string()
        );
    }
}

// ## Host Object Code
//
// Object code is target-specific, so the translated module receives the selected
// target triple and data layout immediately before verification and object
// writing. LIR-to-LLVM lowering itself stays target-independent.

fn materialize_host_object_code(module: &Module<'_>) -> Result<Vec<u8>, LLVMCodeGenerationError> {
    let target_machine = get_target_machine_for_host()?;

    module.set_triple(&target_machine.get_triple());
    module.set_data_layout(&target_machine.get_target_data().get_data_layout());
    verify_generated_llvm_module(module);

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

fn get_target_machine_for_host() -> Result<TargetMachine, LLVMCodeGenerationError> {
    // LLVM target lookup depends on a process-global target registry. Native
    // initialization registers the backend for the machine running this compiler
    // process.
    //
    LLVMTargetRegistry::initialize_native(&InitializationConfig::default()).map_err(|message| {
        LLVMCodeGenerationError::target_unavailable(format!(
            "failed to initialize native LLVM target: {message}"
        ))
    })?;

    // The host triple selects the object-file format and ABI. CPU and feature
    // strings then specialize object materialization for the actual host processor.
    //
    let target_triple = TargetMachine::get_default_triple();
    let target = LLVMTargetRegistry::from_triple(&target_triple).map_err(|message| {
        LLVMCodeGenerationError::target_unavailable(format!(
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
            LLVMCodeGenerationError::target_unavailable(
                "failed to create LLVM target machine for host target",
            )
        })
}
