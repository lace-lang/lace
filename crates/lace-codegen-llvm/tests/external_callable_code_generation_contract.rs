//! LLVM code-generation contracts for sealed bodyless callables.
//!
//! Monomorphic LIR identifies reachable foreign functions and authenticated
//! target operations before LLVM lowering. The backend consumes both identities
//! directly: target operations expand inline, while compatible logical foreign
//! functions share canonical external declarations and preserve their own ABI
//! argument projections.
//!
//! Pointer-shaped foreign calls are different: they still lack a monomorphic
//! runtime transport. They must therefore stop at the earlier implementation seal
//! instead of being mislabeled as an LLVM external-call limitation.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{
    generate_target_artifact_with_llvm, LLVMCodeGenerationErrorKind, TargetArtifact,
    TargetArtifactFormat,
};
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    lower_checked_program, monomorphize_lir, GenericLIRProgram, MonomorphicLIRExternalCallable,
    MonomorphicLIRTargetOperationKind,
};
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
const POSIX_SOURCE: &str = "target(posix_ssize) type SSize;\n";

// Direct Unit is a logical value but contributes no C ABI slot. Both the
// declaration result and its parameter therefore erase at this boundary, while
// the call result remains available as Unit to the enclosing Lace return.
#[test]
fn a_unit_only_foreign_call_lowers_to_an_external_void_call() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let generic = lower_with_target_components(
        "",
        "foreign(\"C\", symbol: \"unit_foreign\") unsafe func notify(payload: Unit);\n\
         func main() -> Unit { return unsafe notify(()) }\n",
    );
    let monomorphic = monomorphize_lir(&generic)
        .expect("later implementation should seal a reachable Unit-only foreign callable");

    let artifact =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::TextualLLVMIR)
            .expect("a scalar-free C ABI call should produce verified LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        panic!("a textual LLVM request should not return object bytes")
    };
    assert!(llvm.contains("declare void @unit_foreign()"), "{llvm}");
    assert!(llvm.contains("call void @unit_foreign()"), "{llvm}");

    let artifact =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::ObjectCode)
            .expect("an unresolved external declaration should not prevent object emission");
    let TargetArtifact::ObjectCode(object) = artifact else {
        panic!("an object request should not return textual LLVM IR")
    };
    assert!(!object.is_empty());
}

// Target operations and foreign functions share one first-reachability ledger,
// but their physical treatments remain independent. Seeing an inline operation
// first must not hide or replace a later native declaration and call.
#[test]
fn an_earlier_target_operation_and_a_later_foreign_call_both_lower() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let generic = lower_with_target_components(
        "",
        "import C\n\
         foreign(\"C\", symbol: \"unit_after_equal\") unsafe func notify(payload: Unit);\n\
         func compare(left: C.Int, right: C.Int) -> Bool {\
             return C.equal(left: left, right: right)\
         }\n\
         func invoke() -> Unit { return unsafe notify(()) }\n",
    );
    let monomorphic = monomorphize_lir(&generic)
        .expect("both scalar target and Unit-only foreign calls should seal");
    let [MonomorphicLIRExternalCallable::TargetOperation(_), MonomorphicLIRExternalCallable::ForeignFunction(_)] =
        monomorphic.reachable_external_callables()
    else {
        panic!("target operation should precede the foreign call in one ordered ledger")
    };

    let artifact =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::TextualLLVMIR)
            .expect("both supported external callable forms should lower");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        panic!("a textual LLVM request should not return object bytes")
    };
    assert!(llvm.contains("icmp eq"), "{llvm}");
    assert!(llvm.contains("declare void @unit_after_equal()"), "{llvm}");
    assert!(llvm.contains("call void @unit_after_equal()"), "{llvm}");
}

// Compatibility is physical, not logical. The two declarations differ in
// labels and direct Unit positions, yet select the same exact UTF-8 symbol and
// materialized C signature. LLVM must consequently contain one declaration and
// two calls, while the monomorphic program still exposes two callable IDs.
#[test]
fn compatible_logical_declarations_share_one_exact_utf8_llvm_symbol() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let generic = lower_with_target_components(
        "",
        "import C\n\
         import POSIX\n\
         foreign(\"C\", symbol: \"shared_\\u{e9}\") unsafe func first(\
             before ignored_before: Unit,\
             int int_value: C.Int,\
             middle ignored_middle: Unit,\
             size size_value: C.Size,\
             after ignored_after: Unit\
         ) -> POSIX.SSize;\n\
         foreign(\"\\u{43}\", symbol: \"shared_é\") unsafe func second(\
             int int_value: C.Int,\
             size size_value: C.Size\
         ) -> POSIX.SSize;\n\
         func call_first(int_value: C.Int, size_value: C.Size) -> POSIX.SSize {\
             return unsafe first(\
                 before: (),\
                 int: int_value,\
                 middle: (),\
                 size: size_value,\
                 after: ()\
             )\
         }\n\
         func call_second(int_value: C.Int, size_value: C.Size) -> POSIX.SSize {\
             return unsafe second(int: int_value, size: size_value)\
         }\n",
    );
    let monomorphic = monomorphize_lir(&generic)
        .expect("compatible foreign declarations should seal as distinct callables");
    assert_eq!(monomorphic.foreign_functions().len(), 2);
    assert_eq!(monomorphic.reachable_foreign_symbol_contracts().len(), 1);

    let artifact =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::TextualLLVMIR)
            .expect("compatible foreign declarations should share a verified LLVM declaration");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        panic!("a textual LLVM request should not return object bytes")
    };
    assert_eq!(
        llvm.lines()
            .filter(|line| line.starts_with("declare "))
            .count(),
        1,
        "{llvm}"
    );
    assert_eq!(
        llvm.lines()
            .filter(|line| line.contains("call i64"))
            .count(),
        2,
        "{llvm}"
    );

    let context = inkwell::context::Context::create();
    let mut nul_terminated_llvm = llvm.as_bytes().to_vec();
    nul_terminated_llvm.push(0);
    let memory = inkwell::memory_buffer::MemoryBuffer::create_from_memory_range_copy(
        &nul_terminated_llvm,
        "shared-foreign-symbol",
    );
    let reparsed = context
        .create_module_from_ir(memory)
        .expect("generated textual LLVM should remain parseable");
    let declaration = reparsed
        .get_function("shared_é")
        .expect("LLVM should preserve the exact decoded UTF-8 symbol");
    assert_eq!(
        declaration.get_linkage(),
        inkwell::module::Linkage::External
    );
    assert_eq!(declaration.get_call_conventions(), 0);
    assert_eq!(declaration.count_params(), 2);
    assert_eq!(declaration.count_basic_blocks(), 0);
    let calls = reparsed
        .get_functions()
        .flat_map(|function| function.get_basic_blocks())
        .flat_map(|block| block.get_instructions())
        .filter_map(|instruction| inkwell::values::CallSiteValue::try_from(instruction).ok())
        .filter(|call| call.get_called_fn_value() == Some(declaration))
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 2);
    assert!(calls.iter().all(|call| call.get_call_convention() == 0));
    assert!(calls.iter().all(|call| call.count_arguments() == 2));

    let artifact =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::ObjectCode)
            .expect("one unresolved shared symbol should still permit object emission");
    let TargetArtifact::ObjectCode(object) = artifact else {
        panic!("an object request should not return textual LLVM IR")
    };
    assert!(!object.is_empty());
}

// Nested operands lower before their enclosing call in LIR order. The Unit
// result of `mark` has no ABI slot in `combine`, but the call itself must remain
// between the two materialized `capture` calls and `combine` receives exactly
// its two C.Int values.
#[test]
fn erased_unit_arguments_preserve_nested_foreign_call_evaluation_order() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let generic = lower_with_target_components(
        "",
        "import C\n\
         foreign(\"C\", symbol: \"capture\") unsafe func capture(value: C.Int) -> C.Int;\n\
         foreign(\"C\", symbol: \"mark\") unsafe func mark(value: C.Int);\n\
         foreign(\"C\", symbol: \"combine\") unsafe func combine(\
             first lhs: C.Int,\
             marker ignored: Unit,\
             second rhs: C.Int\
         ) -> C.Int;\n\
         func invoke(value: C.Int) -> C.Int {\
             return unsafe combine(\
                 first: unsafe capture(value),\
                 marker: unsafe mark(value),\
                 second: unsafe capture(value)\
             )\
         }\n",
    );
    let monomorphic =
        monomorphize_lir(&generic).expect("nested scalar and Unit foreign calls should seal");
    let artifact =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::TextualLLVMIR)
            .expect("nested foreign calls should produce verified LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        panic!("a textual LLVM request should not return object bytes")
    };

    let call_lines = llvm
        .lines()
        .filter(|line| line.contains(" call "))
        .collect::<Vec<_>>();
    assert_eq!(call_lines.len(), 4, "{llvm}");
    assert!(call_lines[0].contains("@capture(i32"), "{llvm}");
    assert!(call_lines[1].contains("call void @mark(i32"), "{llvm}");
    assert!(call_lines[2].contains("@capture(i32"), "{llvm}");
    assert!(
        call_lines[3].contains("@combine(i32") && !call_lines[3].contains("void"),
        "{llvm}"
    );
    assert_eq!(call_lines[3].matches("i32").count(), 3, "{llvm}");
}

// The call below invokes only an ordinary generic Lace function. Its closed
// conformance evidence selects C.equal, so no executable instruction directly
// names the target operation. The sealed inventory still retains the operation,
// while code generation emits no comparison, declaration, or native dependency.
//
#[test]
fn an_evidence_only_target_operation_emits_no_llvm_entity() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let c_extension = "interface TargetEquality {\n\
                           func equal(left lhs: Int, right rhs: Int) -> Bool\n\
                       }\n\
                       implement TargetEquality for Unit {}\n\
                       func retain<T: TargetEquality>(value: T) -> T { return value }\n";
    let generic = lower_with_target_components(
        c_extension,
        "import C\n\
         func main(value: Unit) -> Unit { return C.retain(value) }\n",
    );
    let monomorphic = monomorphize_lir(&generic)
        .expect("later implementation should seal an evidence-only target operation");
    let [operation] = monomorphic.target_operations() else {
        panic!("the closed evidence should retain exactly one target operation")
    };
    assert_eq!(operation.kind(), MonomorphicLIRTargetOperationKind::CEqual);
    assert!(monomorphic.foreign_functions().is_empty());
    assert!(monomorphic.reachable_foreign_symbol_contracts().is_empty());

    let artifact =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::TextualLLVMIR)
            .expect("evidence-only target reachability should generate verified LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        panic!("a textual LLVM request should not return object bytes")
    };
    assert!(!llvm.contains("icmp eq"));
    assert!(!llvm.contains("declare "));

    let artifact =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::ObjectCode)
            .expect("evidence-only target reachability should produce object code");
    let TargetArtifact::ObjectCode(object) = artifact else {
        panic!("an object request should not return textual LLVM IR")
    };
    assert!(!object.is_empty());
}

// Evidence can retain a foreign provider even when no body instruction calls
// it. The canonical declaration remains part of the generated module because
// the sealed witness graph names that callable, but no relocation-producing
// call is invented.
#[test]
fn an_evidence_only_foreign_provider_emits_a_declaration_without_a_call() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let generic = lower_with_target_components(
        "",
        "foreign(\"C\", symbol: \"release_symbol\") unsafe func release();\n\
         interface Releasable { unsafe func release() -> Unit }\n\
         implement Releasable for Int32 {}\n\
         func retain<T: Releasable>(value: T) -> T { return value }\n\
         func main() -> Int32 { return retain(0) }\n",
    );
    let monomorphic = monomorphize_lir(&generic)
        .expect("reachable foreign evidence should seal without a body call");
    assert_eq!(monomorphic.foreign_functions().len(), 1);
    assert_eq!(monomorphic.reachable_foreign_symbol_contracts().len(), 1);

    let artifact =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::TextualLLVMIR)
            .expect("foreign evidence should produce verified LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        panic!("a textual LLVM request should not return object bytes")
    };
    assert!(llvm.contains("declare void @release_symbol()"), "{llvm}");
    assert!(!llvm.contains("call void @release_symbol()"), "{llvm}");

    let artifact =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::ObjectCode)
            .expect("an unused external declaration should permit object emission");
    let TargetArtifact::ObjectCode(object) = artifact else {
        panic!("an object request should not return textual LLVM IR")
    };
    assert!(!object.is_empty());
}

// Source metadata alone creates no native dependency. This pointer-shaped
// declaration is intentionally uncalled: it never reaches monomorphic LIR, so
// the earlier implementation transport boundary is irrelevant and LLVM sees no symbol.
#[test]
fn a_dormant_pointer_foreign_declaration_adds_no_llvm_entity() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let generic = lower_with_target_components(
        "",
        "import C\n\
         foreign(\"C\", symbol: \"dormant_pointer_foreign\") unsafe func dormant(\
             pointer: C.RawPtr\
         );\n\
         func main() -> Int32 { return 0 }\n",
    );
    let monomorphic = monomorphize_lir(&generic)
        .expect("unreachable pointer metadata should not enter runtime LIR");
    assert!(monomorphic.foreign_functions().is_empty());
    assert!(monomorphic.reachable_foreign_symbol_contracts().is_empty());

    let artifact =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::TextualLLVMIR)
            .expect("a pure program beside dormant metadata should generate LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        panic!("a textual LLVM request should not return object bytes")
    };
    assert!(!llvm.contains("dormant_pointer_foreign"), "{llvm}");
    assert!(!llvm.contains("declare "), "{llvm}");

    let artifact =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::ObjectCode)
            .expect("dormant foreign metadata should not prevent object emission");
    let TargetArtifact::ObjectCode(object) = artifact else {
        panic!("an object request should not return textual LLVM IR")
    };
    assert!(!object.is_empty());
}

// Foreign and Lace functions are independently valid in monomorphic LIR but
// enter one LLVM global namespace. The backend must reject the conflict before
// declaration lowering rather than panicking or binding `external_main` to the
// Lace entry-point body merely because both spell their native name `main`.
#[test]
fn a_foreign_symbol_colliding_with_lace_linkage_is_a_structured_failure() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let generic = lower_with_target_components(
        "",
        "foreign(\"C\", symbol: \"main\") unsafe func external_main();\n\
         func main() -> Int32 {\
             unsafe external_main();\
             return 0\
         }\n",
    );
    let monomorphic = monomorphize_lir(&generic)
        .expect("the logical foreign and Lace identities should seal independently");

    let error =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::TextualLLVMIR)
            .expect_err("one LLVM global name cannot retain both logical contracts");
    assert_eq!(error.kind(), LLVMCodeGenerationErrorKind::UnsupportedLIR);
    assert_eq!(
        error.to_string(),
        "LLVM code generation cannot preserve reachable foreign symbol `main` because it collides with Lace function `main` at native linkage `main`",
    );
}

// LLVM assigns semantic meaning to its `llvm.` intrinsic prefix. Treating one
// of those names as an ordinary external declaration would violate Lace's
// exact-symbol promise even when no current backend intrinsic shares it.
#[test]
fn an_llvm_reserved_foreign_symbol_is_a_structured_failure() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let generic = lower_with_target_components(
        "",
        "foreign(\"C\", symbol: \"llvm.user_foreign\") unsafe func invoke();\n\
         func main() -> Unit { return unsafe invoke() }\n",
    );
    let monomorphic = monomorphize_lir(&generic)
        .expect("the backend-reserved prefix is not a logical LIR concern");

    let error = generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::ObjectCode)
        .expect_err("LLVM-reserved names cannot preserve ordinary exact foreign identity");
    assert_eq!(error.kind(), LLVMCodeGenerationErrorKind::UnsupportedLIR);
    assert_eq!(
        error.to_string(),
        "LLVM code generation cannot preserve reachable foreign symbol `llvm.user_foreign` because names beginning with `llvm.` are reserved by LLVM",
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
    let generic = lower_with_target_components(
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

/// Checks and lowers one primary source against authenticated target components.
///
/// Supplying complete C and POSIX components lets tests authenticate every
/// initial scalar carrier and `C.equal`. The Unit-only foreign test deliberately
/// imports neither component, proving that selecting the C calling convention
/// does not itself make a target module or scalar runtime value reachable.
fn lower_with_target_components(c_extension: &str, primary_source: &str) -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let c_source = format!("{C_SOURCE}{c_extension}");
    let c = parse_plain_module(&mut sources, "llvm-external-codegen-c.lace", &c_source)
        .expect("the complete C target component should parse");
    let posix = parse_plain_module(
        &mut sources,
        "llvm-external-codegen-posix.lace",
        POSIX_SOURCE,
    )
    .expect("the complete POSIX target component should parse");
    let primary = parse_plain_module(
        &mut sources,
        "llvm-external-codegen-primary.lace",
        primary_source,
    )
    .expect("the external-call code-generation fixture should parse");

    let c_chunks = [ModuleSyntaxInput::new(11, c.module())];
    let posix_chunks = [ModuleSyntaxInput::new(12, posix.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", &posix_chunks),
        ),
    ];
    let known_modules = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let available_modules = [EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX];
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
    .expect("the external-call code-generation fixture should pass semantic checking");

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
