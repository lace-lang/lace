//! LLVM contracts for authenticated target-owned operations.
//!
//! `C.equal` is selected by its sealed program-owned target-operation identity,
//! not by source spelling. The fixture deliberately defines an ordinary Lace
//! function with the same base name and calls both: the ordinary identity must
//! remain a call, while the target identity becomes an inline integer compare
//! with no external symbol or runtime dependency.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    lower_checked_program, monomorphize_lir, MonomorphicLIRCompilerOperationKind,
    MonomorphicLIRFunction, MonomorphicLIRProgram,
};
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    SemanticProgramInput,
};
use lace_source::SourceManager;
use lace_target::{resolve_target, Target};

const C_SOURCE: &str = "target(c_int) type Int;\n\
                        target(c_size) type Size;\n\
                        target(c_raw_pointer) type RawPtr;\n\
                        target(c_pointer) type Ptr<T>;\n\
                        target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";

#[test]
fn c_equal_lowers_inline_by_authenticated_identity() {
    if resolve_target(Target::Host).c_abi().is_none() {
        return;
    }
    let program = compiler_operation_program();
    let operation = program
        .compiler_operations()
        .iter()
        .find(|operation| {
            operation.kind()
                == MonomorphicLIRCompilerOperationKind::Target(
                    lace_ir::MonomorphicLIRTargetOperationKind::CEqual,
                )
        })
        .expect("the source should reach authenticated C.equal");
    assert_eq!(
        operation.kind(),
        MonomorphicLIRCompilerOperationKind::Target(
            lace_ir::MonomorphicLIRTargetOperationKind::CEqual,
        ),
    );
    assert!(program.foreign_functions().is_empty());
    assert!(program.reachable_foreign_symbol_contracts().is_empty());

    let artifact =
        generate_target_artifact_with_llvm(&program, TargetArtifactFormat::TextualLLVMIR)
            .expect("an authenticated C.equal call should produce verified LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        panic!("a textual LLVM request should not return object bytes")
    };

    let ordinary_equal = function_named(&program, "equal");
    let compare = llvm_function_definition(&llvm, function_named(&program, "compare"));
    assert!(compare.contains(&format!("call i1 @{}(", ordinary_equal.linkage_name())));
    assert!(compare.contains("icmp eq i32 %lhs, %rhs"));
    assert!(compare.contains("ret i1 %"));
    assert!(!llvm.contains("declare "));
    assert_eq!(llvm.matches("icmp eq i32").count(), 1);

    let artifact = generate_target_artifact_with_llvm(&program, TargetArtifactFormat::ObjectCode)
        .expect("inline C.equal should produce object code without a sidecar provider");
    let TargetArtifact::ObjectCode(object) = artifact else {
        panic!("an object request should not return textual LLVM IR")
    };
    assert!(!object.is_empty());
}

fn compiler_operation_program() -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let c = parse_plain_module(&mut sources, "llvm-target-operation-c.lace", C_SOURCE)
        .expect("the complete C target component should parse");
    let primary = parse_plain_module(
        &mut sources,
        "llvm-target-operation-primary.lace",
        "import C\n\
         func equal(left lhs: C.Int, right rhs: C.Int) -> Bool { return false }\n\
         func compare(left lhs: C.Int, right rhs: C.Int) -> Bool {\n\
             let _ = equal(left: lhs, right: rhs)\n\
             return C.equal(left: lhs, right: rhs)\n\
         }\n",
    )
    .expect("the target-operation source should parse");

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
    .expect("the authenticated target-operation source should pass semantic checking");
    let generic = lower_checked_program(&checked)
        .expect("the checked target-operation source should lower to generic LIR");
    monomorphize_lir(&generic)
        .expect("the authenticated target operation should seal before LLVM lowering")
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    display_name: &str,
) -> &'program MonomorphicLIRFunction {
    let matches = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == display_name)
        .collect::<Vec<_>>();
    let [function] = matches.as_slice() else {
        panic!(
            "expected one monomorphic `{display_name}` function, found {}",
            matches.len()
        )
    };
    function
}

fn llvm_function_definition<'ir>(llvm: &'ir str, function: &MonomorphicLIRFunction) -> &'ir str {
    let linkage = format!("@{}(", function.linkage_name());
    let header = llvm
        .lines()
        .find(|line| line.starts_with("define ") && line.contains(&linkage))
        .unwrap_or_else(|| {
            panic!(
                "LLVM module should define `{}`:\n{llvm}",
                function.linkage_name()
            )
        });
    let start = llvm
        .find(header)
        .expect("the selected LLVM header remains in its source module");
    let definition = &llvm[start..];
    let end = definition
        .find("\n}\n")
        .map(|end| end + "\n}\n".len())
        .unwrap_or_else(|| {
            panic!(
                "LLVM definition `{}` should close:\n{definition}",
                function.linkage_name()
            )
        });
    &definition[..end]
}
