// # Mapping Lace Targets to LLVM Target Machines
//
// A compilation **target** is the machine and ABI environment that receives the
// generated code.
// Object-code emission cannot work from that Lace-level request alone: LLVM
// needs a `TargetMachine` built from a registered LLVM target, target triple,
// CPU name, feature string, and code-generation policy.
//
// This file is the boundary between those two notions of a target.
// It accepts a compiler-neutral Lace `Target` and produces the LLVM
// `TargetMachine` required by the enclosing request-owned backend adapter.
// Target identity remains owned by `lace-target`; this module owns only the
// LLVM mapping.
//
// The current backend deliberately supports only the **host target**: the
// machine and ABI environment running this compiler process.
// That narrow target model keeps the public API honest while target
// configuration is not yet a supported Lace concept, but the LLVM side is still
// fallible because support for the host depends on the LLVM library linked into
// the process.

// ## Dependencies
//
// LLVM target machines come from Inkwell's wrapper around LLVM's process-global
// target registry.
// Code-generation failures at this boundary are environmental failures rather
// than user-language diagnostics, so they are reported as `TargetUnavailable`.

use inkwell::targets::{
    CodeModel, InitializationConfig, RelocMode, Target as LLVMTarget, TargetMachine, TargetTriple,
};
use inkwell::OptimizationLevel;
use lace_target::Target;

use crate::LLVMCodeGenerationError;

// ## Compiler-Neutral Target Identity
//
// `Target` selects the compiler contract that this adapter must honor. It does
// not carry LLVM triples, CPU names, feature strings, or tuning controls. Those
// are resolved below from LLVM for the host identity; they must not migrate into
// the leaf identity merely because this backend needs them.

// ## Creating LLVM Target Machines
//
// The request-owned backend target adapter asks this module to turn the target
// identity retained by monomorphic LIR into LLVM's executable representation.
// The dispatcher stays small because the host target is the only public target
// today; adding another target should add another explicit mapping branch rather
// than smuggling LLVM concepts into `Target`.

pub(super) fn create_llvm_target_machine(
    target: Target,
) -> Result<TargetMachine, LLVMCodeGenerationError> {
    match target {
        Target::Host => create_llvm_target_machine_for_host(),
    }
}

// ## Host Target Machines
//
// LLVM/Inkwell impose the shape of the host path:
//
// 1. native target support must be initialized in the process-global registry;
// 2. an LLVM target must be found for the chosen target triple;
// 3. target-machine construction must receive a triple, CPU name, feature
//    string, optimization level, relocation mode, and code model.
//
// Lace chooses the values that satisfy those requirements.
// For `Target::Host`, Lace chooses LLVM's default triple and LLVM's host CPU and
// feature strings.
// For backend policy, Lace chooses unoptimized position-independent object code
// with LLVM's default code model.

const HOST_OPTIMIZATION_LEVEL: OptimizationLevel = OptimizationLevel::None;
const HOST_RELOCATION_MODE: RelocMode = RelocMode::PIC;
const HOST_CODE_MODEL: CodeModel = CodeModel::Default;

fn create_llvm_target_machine_for_host() -> Result<TargetMachine, LLVMCodeGenerationError> {
    initialize_native_llvm_target()?;

    let target_triple = TargetMachine::get_default_triple();
    let llvm_target = find_llvm_target_for_host_triple(&target_triple)?;

    create_target_machine_for_host(&llvm_target, &target_triple)
}

fn initialize_native_llvm_target() -> Result<(), LLVMCodeGenerationError> {
    // LLVM target support is registered process-wide.
    // Inkwell exposes the externally imposed requirement as an explicit
    // initialization call; Lace's policy choice here is to use Inkwell's default
    // native initialization profile rather than a narrower hand-picked set of
    // native target services.
    LLVMTarget::initialize_native(&InitializationConfig::default()).map_err(|message| {
        LLVMCodeGenerationError::target_unavailable(format!(
            "failed to initialize native LLVM target: {message}"
        ))
    })
}

fn find_llvm_target_for_host_triple(
    target_triple: &TargetTriple,
) -> Result<LLVMTarget, LLVMCodeGenerationError> {
    // The host path uses LLVM's default triple, which describes the host
    // platform.
    // Looking that triple up after native initialization should succeed on a
    // supported build, but the lookup remains fallible because the registry is
    // populated by the linked LLVM library rather than by Rust's type system.
    LLVMTarget::from_triple(target_triple).map_err(|message| {
        LLVMCodeGenerationError::target_unavailable(format!(
            "failed to find LLVM target for host triple `{}`: {}",
            target_triple.as_str().to_string_lossy(),
            message.to_string()
        ))
    })
}

fn create_target_machine_for_host(
    llvm_target: &LLVMTarget,
    target_triple: &TargetTriple,
) -> Result<TargetMachine, LLVMCodeGenerationError> {
    // LLVM accepts caller-provided CPU and feature strings.
    // The host path deliberately supplies the compiler process's host values,
    // while the explicit policy constants keep tuning out of the public API
    // until Lace has a real target configuration model.
    let cpu = TargetMachine::get_host_cpu_name().to_string();
    let features = TargetMachine::get_host_cpu_features().to_string();

    llvm_target
        .create_target_machine(
            target_triple,
            &cpu,
            &features,
            HOST_OPTIMIZATION_LEVEL,
            HOST_RELOCATION_MODE,
            HOST_CODE_MODEL,
        )
        .ok_or_else(|| {
            LLVMCodeGenerationError::target_unavailable(
                "failed to create LLVM target machine for host target",
            )
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn host_identity_maps_to_llvm_default_host_triple() {
        let target_machine = create_llvm_target_machine(Target::Host)
            .expect("the LLVM build used by backend tests should support its host");
        let mapped_triple = target_machine.get_triple();
        let default_host_triple = TargetMachine::get_default_triple();

        assert_eq!(
            mapped_triple.as_str().to_bytes(),
            default_host_triple.as_str().to_bytes()
        );
    }
}
