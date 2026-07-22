//! LLVM readiness contracts for sealed bodyless callables.
//!
//! Monomorphic LIR deliberately learns how to identify reachable foreign
//! functions and authenticated target operations before LLVM learns how to
//! implement either call kind. The public backend boundary must reject those
//! otherwise-valid programs before an LLVM context or module exists. These
//! contracts isolate that handoff with Unit-only functions, so target-integer
//! readiness cannot accidentally hide a missing external-call check.
//!
//! Pointer-shaped foreign calls are different: they still lack a monomorphic
//! runtime transport. They must therefore stop at the earlier implementation seal
//! instead of being mislabeled as an LLVM external-call limitation.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{
    generate_target_artifact_with_llvm, LLVMCodeGenerationErrorKind, TargetArtifactFormat,
};
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{lower_checked_program, monomorphize_lir, GenericLIRProgram};
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    SemanticProgramInput,
};
use lace_source::SourceManager;
use lace_target::{resolve_target, ForeignCallingConvention, Target};

const C_SOURCE: &str = "target(c_int) type Int;\n\
                        target(c_size) type Size;\n\
                        target(c_raw_pointer) type RawPtr;\n\
                        target(c_pointer) type Ptr<T>;\n\
                        target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";

// A foreign declaration whose complete logical signature is Unit has no
// target-owned scalar to trigger the existing later implementation type check. Reaching
// this call therefore proves that readiness recognizes the callable identity
// itself and assigns the missing physical call lowering to later implementation.
//
#[test]
fn a_unit_only_foreign_call_stops_before_private_llvm_lowering() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let generic = lower_with_c(
        "",
        "foreign(\"C\", symbol: \"unit_foreign\") unsafe func notify(payload: Unit);\n\
         func main() -> Unit { return unsafe notify(()) }\n",
    );
    let monomorphic = monomorphize_lir(&generic)
        .expect("later implementation should seal a reachable Unit-only foreign callable");

    let error = generate_target_artifact_with_llvm(
        &monomorphic,
        Target::Host,
        TargetArtifactFormat::TextualLLVMIR,
    )
    .expect_err("later implementation must implement foreign LLVM declarations and calls");

    assert_eq!(error.kind(), LLVMCodeGenerationErrorKind::UnsupportedLIR);
    assert_eq!(
        error.to_string(),
        "LLVM code generation cannot lower reachable foreign callable `notify` (symbol `unit_foreign`) yet; external C ABI calls are described outside the source",
    );
}

// The call below invokes only an ordinary generic Lace function. Its closed
// conformance evidence selects C.equal, so no executable instruction directly
// names the target operation. Readiness must nevertheless inspect the sealed
// evidence-reachable inventory and assign that authenticated operation to the
// later implementation target adapter instead of letting it enter private LLVM lowering.
//
#[test]
fn an_evidence_only_target_operation_stops_before_private_llvm_lowering() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let c_extension = "interface TargetEquality {\n\
                           func equal(left lhs: Int, right rhs: Int) -> Bool\n\
                       }\n\
                       implement TargetEquality for Unit {}\n\
                       func retain<T: TargetEquality>(value: T) -> T { return value }\n";
    let generic = lower_with_c(
        c_extension,
        "import C\n\
         func main(value: Unit) -> Unit { return C.retain(value) }\n",
    );
    let monomorphic = monomorphize_lir(&generic)
        .expect("later implementation should seal an evidence-only target operation");

    let error = generate_target_artifact_with_llvm(
        &monomorphic,
        Target::Host,
        TargetArtifactFormat::TextualLLVMIR,
    )
    .expect_err("later implementation must implement authenticated target operations in LLVM");

    assert_eq!(error.kind(), LLVMCodeGenerationErrorKind::UnsupportedLIR);
    assert_eq!(
        error.to_string(),
        "LLVM code generation cannot lower reachable target operation `C.equal` yet; target-operation LLVM lowering is described outside the source",
    );
}

// A pointer-shaped call cannot produce sealed monomorphic LIR yet. This check
// protects the phase boundary itself: later implementation must not suppress the focused later implementation
// diagnostic merely because the pointer occurs in a foreign signature.
//
#[test]
fn a_pointer_shaped_foreign_call_remains_at_the_issue_80_seal() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let generic = lower_with_c(
        "",
        "import C\n\
         foreign(\"C\", symbol: \"pointer_foreign\") unsafe func release(pointer: C.RawPtr);\n\
         func main(pointer: C.RawPtr) -> Unit { return unsafe release(pointer) }\n",
    );

    let error = monomorphize_lir(&generic)
        .expect_err("pointer transport must remain the later implementation monomorphic boundary");
    let [diagnostic] = error.diagnostics() else {
        panic!("one reachable raw-pointer signature should produce one diagnostic")
    };

    assert_eq!(
        diagnostic.message(),
        "monomorphic LIR cannot represent target-pointer runtime values yet",
    );
    assert!(
        diagnostic
            .notes()
            .iter()
            .any(|note| note.message().contains("later implementation")),
        "the pointer diagnostic should remain assigned to later implementation",
    );
}

/// Checks and lowers one primary source against an authenticated C component.
///
/// Supplying the complete component lets the target-operation test authenticate
/// C.equal normally. The Unit-only foreign test deliberately does not import
/// C, proving that selecting the C calling convention does not itself make a
/// target module or scalar runtime value reachable.
fn lower_with_c(c_extension: &str, primary_source: &str) -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let c_source = format!("{C_SOURCE}{c_extension}");
    let c = parse_plain_module(&mut sources, "llvm-external-readiness-c.lace", &c_source)
        .expect("the complete C target component should parse");
    let primary = parse_plain_module(
        &mut sources,
        "llvm-external-readiness-primary.lace",
        primary_source,
    )
    .expect("the external-call readiness fixture should parse");

    let c_chunks = [ModuleSyntaxInput::new(11, c.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &c_chunks),
    )];
    let known_modules = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available_modules = [EnvironmentModuleRole::C];
    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            resolve_target(Target::Host),
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
    .expect("the external-call readiness fixture should pass semantic checking");

    lower_checked_program(&checked)
        .expect("the checked external-call fixture should lower to generic LIR")
}

/// Reports whether the selected host supplies the initial C-call contract.
fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}
