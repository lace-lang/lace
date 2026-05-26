// # Compilation Targets (`target.rs`)

// A compilation **target** (usually just "target") is a particular machine (real or virtual), environment, etc.
// that code can be generated for. Code generated for one target is not, in general,
// usable on another target.
//
// The `Target` type represents a target supported by our compiler.
// Currently we only support compilation for the **host**: the machine
// environment of the compiler process itself.

/// Target machine and environment for compilation.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Target {
    /// The machine and ABI environment running this compiler process.
    ///
    Host,
}

// ## LLVM Target Machines
//
// LLVM represents a target using the `TargetMachine` type;
// we thus distinguish between the `Target` understood at the Lace compiler's level
// and the `TargetMachine` used by LLVM. A target can be mapped to its corresponding
// target machine with `get_llvm_target_machine`:
//

pub(super) fn get_llvm_target_machine(
    target: Target,
) -> Result<TargetMachine, LLVMCodeGenerationError> {
    // Because only the host target is supported, the implementation is trivial:
    //
    match target {
        Target::Host => get_llvm_target_machine_for_host(),
    }
}

// ### Host Target Machine
//
// We support looking up an LLVM target machine that corresponds to the host target:

fn get_llvm_target_machine_for_host() -> Result<TargetMachine, LLVMCodeGenerationError> {
    // TODO: Hi agent. Please update the discussion here to be accurate
    // to what is actually going on and why it works the way it does.
    // The existing prose was extremely unclear on what aspects of the policy
    // act as externally-imposed constraints (and among those which arise from
    // LLVM itself vs. Inkwell), and which are design choices being made in
    // our codebase.

    // LLVM uses a process-global registry of targets (`LLVMTarget`) keyed by
    // target triples (e.g., `x86_64-unknown-linux-gnu`) to represent the code generation
    // targets that are supported by the instance of LLVM linked into the process.
    // It is not statically guaranteed that any particular target will be present
    // in that registry, so getting a target machine for the host involves a
    // few setup and lookup steps, each of which can fail.
    //
    // We start by requesting that LLVM initialize the "native" target, which is the
    // target corresponding to the host machine. This step may fail if support for the
    // host target is not linked in. If this step succeeds, then the host target should
    // be present in the process-global target registry.

    LLVMTarget::initialize_native(&InitializationConfig::default()).map_err(|message| {
        LLVMCodeGenerationError::target_unavailable(format!(
            "failed to initialize native LLVM target: {message}"
        ))
    })?;

    // Next, we look up the LLVM target for the host in the registry, using a
    // "default" target triple. Just as the "native" target above corresponds
    // to the host, the "default" target triple also corresponds to the host.
    //
    // In principle, lookup should not fail if initialization of the native
    // target succeeded, but we handle failure here just in case.

    let target_triple = TargetMachine::get_default_triple();
    let llvm_target = LLVMTarget::from_triple(&target_triple).map_err(|message| {
        LLVMCodeGenerationError::target_unavailable(format!(
            "failed to find LLVM target for host triple: {}",
            message.to_string()
        ))
    })?;

    // We now have enough information to create an LLVM target machine, based on
    // the chosen LLVM target and the target triple.
    //
    // Note that we make certain policy choices here such as optimization level
    // and whether to use position-independent code. These choices are not currently
    // exposed to the user of the Lace compiler.

    let cpu = TargetMachine::get_host_cpu_name().to_string();
    let features = TargetMachine::get_host_cpu_features().to_string();
    llvm_target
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

use inkwell::targets::{
    CodeModel, InitializationConfig, RelocMode, Target as LLVMTarget, TargetMachine,
};
use inkwell::OptimizationLevel;

use crate::LLVMCodeGenerationError;
