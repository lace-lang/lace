// # Mapping Lace Targets to LLVM Target Machines
//
// A compilation **target** is the machine and ABI environment that receives the
// generated code.
// Object-code emission cannot work from that Lace-level request alone: LLVM
// needs a `TargetMachine` built from a registered LLVM target, target triple,
// CPU name, feature string, and code-generation policy.
//
// This file is the boundary between those two notions of a target.
// It accepts a Lace `Target` from the backend API and produces the LLVM
// `TargetMachine` required by artifact materialization.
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

use crate::LLVMCodeGenerationError;

// ## Lace Targets
//
// Lace keeps target selection at the level the compiler can currently honor.
// Because `Target` has no fields today, callers cannot specify target triples,
// CPU names, feature strings, or tuning controls.
// Those controls belong in this API only when the compiler can validate and
// propagate them deliberately.

/// Machine and ABI environment for generated Lace code.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Target {
    /// The machine and ABI environment running this compiler process.
    ///
    Host,
}

impl Target {
    /// Returns the stable Lace-level name of this compilation target.
    ///
    /// This name describes the selected target contract rather than LLVM's
    /// concrete host triple, CPU, or feature set.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Host => "host",
        }
    }
}

// ## Creating LLVM Target Machines
//
// Artifact materialization asks this module to turn the Lace target request into
// the LLVM representation that can emit object code.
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
