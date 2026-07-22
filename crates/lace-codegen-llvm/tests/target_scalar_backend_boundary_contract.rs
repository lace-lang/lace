//! End-to-end LLVM contracts for sealed target-owned integer values.
//!
//! Monomorphic LIR owns the logical identities and mathematical values of
//! `C.Int`, `C.Size`, and `POSIX.SSize`; its retained target description owns
//! their ABI layouts. These tests observe the resulting function interfaces,
//! constants, Unit erasure, LLVM verification, and object emission together so
//! no Rust carrier or unrelated Lace built-in can become an accidental layout
//! authority.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{lower_checked_program, monomorphize_lir, MonomorphicLIRProgram};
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
const POSIX_SOURCE: &str = "target(posix_ssize) type SSize;\n";

#[test]
fn sealed_target_integer_values_use_checked_widths_and_preserve_unit_erasure() {
    if !host_supports_initial_target_integers() {
        return;
    }
    let program = target_integer_program();
    assert_eq!(program.target_description(), resolve_target(Target::Host));

    let artifact =
        generate_target_artifact_with_llvm(&program, TargetArtifactFormat::TextualLLVMIR)
            .expect("all initial target integers should produce verified LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        panic!("a textual LLVM request should not return object bytes")
    };

    let relay_c_int = function_named(&program, "relay_c_int");
    let relay_c_int_header = llvm_function_header(&llvm, relay_c_int.linkage_name());
    assert!(relay_c_int_header.starts_with("define i32 "));
    assert!(relay_c_int_header.contains("(i32 %value)"));
    assert!(!relay_c_int_header.contains("leading"));
    assert!(!relay_c_int_header.contains("trailing"));

    let c_int_maximum = llvm_function_definition(
        &llvm,
        function_named(&program, "c_int_maximum").linkage_name(),
    );
    assert!(c_int_maximum.contains(&format!(
        "call i32 @{}(i32 2147483647)",
        relay_c_int.linkage_name()
    )));

    let relay_c_size = function_named(&program, "relay_c_size");
    assert!(llvm_function_header(&llvm, relay_c_size.linkage_name()).starts_with("define i64 "));
    let c_size_maximum = llvm_function_definition(
        &llvm,
        function_named(&program, "c_size_maximum").linkage_name(),
    );
    assert!(c_size_maximum.contains(&format!(
        "call i64 @{}(i64 -1)",
        relay_c_size.linkage_name()
    )));

    let relay_posix_ssize = function_named(&program, "relay_posix_ssize");
    assert!(
        llvm_function_header(&llvm, relay_posix_ssize.linkage_name()).starts_with("define i64 ")
    );
    let posix_ssize_maximum = llvm_function_definition(
        &llvm,
        function_named(&program, "posix_ssize_maximum").linkage_name(),
    );
    assert!(posix_ssize_maximum.contains(&format!(
        "call i64 @{}(i64 9223372036854775807)",
        relay_posix_ssize.linkage_name()
    )));

    let consume_c_int = llvm_function_header(
        &llvm,
        function_named(&program, "consume_c_int").linkage_name(),
    );
    assert!(consume_c_int.starts_with("define void "));
    assert!(consume_c_int.contains("(i32 %value)"));
    assert!(
        llvm.lines()
            .any(|line| line.ends_with(" = type { i32, i64, i64, {} }")),
        "stored target integers should use their checked widths while Unit keeps a zero-sized slot:\n{llvm}"
    );
    let read_bundle_size = llvm_function_definition(
        &llvm,
        function_named(&program, "read_bundle_size").linkage_name(),
    );
    assert!(
        read_bundle_size
            .lines()
            .any(|line| line.contains("extractvalue") && line.ends_with(", 1")),
        "target-integer projection should preserve its logical field ordinal:\n{read_bundle_size}"
    );
    let replace_bundle_size = llvm_function_definition(
        &llvm,
        function_named(&program, "replace_bundle_size").linkage_name(),
    );
    assert!(
        replace_bundle_size.lines().any(|line| {
            line.contains("insertvalue")
                && line.contains("i64 %replacement")
                && line.ends_with(", 1")
        }),
        "target-integer update should preserve its logical field ordinal:\n{replace_bundle_size}"
    );
    let merge_c_size = llvm_function_definition(
        &llvm,
        function_named(&program, "merge_c_size").linkage_name(),
    );
    assert!(
        merge_c_size.contains(" = phi i64 "),
        "C.Size should remain materialized across a control-flow join:\n{merge_c_size}"
    );
    assert!(
        !llvm
            .lines()
            .filter(|line| !line.starts_with("target datalayout"))
            .any(|line| line.contains("i128")),
        "target values should not acquire an i128 program representation:\n{llvm}"
    );

    let artifact = generate_target_artifact_with_llvm(&program, TargetArtifactFormat::ObjectCode)
        .expect("the same retained target should produce object code");
    let TargetArtifact::ObjectCode(object) = artifact else {
        panic!("an object request should not return textual LLVM IR")
    };
    assert!(!object.is_empty());
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    display_name: &str,
) -> &'program lace_ir::MonomorphicLIRFunction {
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

fn llvm_function_header<'ir>(module: &'ir str, linkage_name: &str) -> &'ir str {
    let linkage = format!("@{linkage_name}(");
    module
        .lines()
        .find(|line| line.starts_with("define ") && line.contains(&linkage))
        .unwrap_or_else(|| panic!("LLVM module should define `{linkage_name}`:\n{module}"))
}

fn llvm_function_definition<'ir>(module: &'ir str, linkage_name: &str) -> &'ir str {
    let header = llvm_function_header(module, linkage_name);
    let start = module
        .find(header)
        .expect("a selected LLVM header remains in its source module");
    let definition = &module[start..];
    let end = definition
        .find("\n}\n")
        .map(|end| end + "\n}\n".len())
        .unwrap_or_else(|| panic!("LLVM definition `{linkage_name}` should close:\n{definition}"));
    &definition[..end]
}

/// Checks and seals all three initial target integers without an external call.
///
/// Keeping the values in ordinary Lace functions isolates scalar and aggregate
/// representation from the separate foreign-call publication work.
fn target_integer_program() -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let c = parse_plain_module(&mut sources, "llvm-boundary-c.lace", C_SOURCE)
        .expect("the complete C target component should parse");
    let posix = parse_plain_module(&mut sources, "llvm-boundary-posix.lace", POSIX_SOURCE)
        .expect("the complete POSIX target component should parse");
    let primary = parse_plain_module(
        &mut sources,
        "llvm-target-scalar-boundary.lace",
        "import C\n\
         import POSIX\n\
         func relay_c_int(leading: Unit, value: C.Int, trailing: Unit) -> C.Int {\n\
             return value\n\
         }\n\
         func c_int_maximum() -> C.Int {\n\
             return relay_c_int((), 2_147_483_647, ())\n\
         }\n\
         func relay_c_size(value: C.Size) -> C.Size { return value }\n\
         func c_size_maximum() -> C.Size {\n\
             return relay_c_size(18_446_744_073_709_551_615)\n\
         }\n\
         func relay_posix_ssize(value: POSIX.SSize) -> POSIX.SSize { return value }\n\
         func posix_ssize_maximum() -> POSIX.SSize {\n\
             return relay_posix_ssize(9_223_372_036_854_775_807)\n\
         }\n\
         func consume_c_int(value: C.Int) -> Unit { return }\n\
         struct ScalarBundle {\n\
             var c_int: C.Int\n\
             var c_size: C.Size\n\
             var posix_ssize: POSIX.SSize\n\
             var marker: Unit\n\
         }\n\
         func make_bundle(\n\
             c_int: C.Int,\n\
             c_size: C.Size,\n\
             posix_ssize: POSIX.SSize\n\
         ) -> ScalarBundle {\n\
             return ScalarBundle(\n\
                 c_int: c_int,\n\
                 c_size: c_size,\n\
                 posix_ssize: posix_ssize,\n\
                 marker: ()\n\
             )\n\
         }\n\
         func read_bundle_size(bundle: ScalarBundle) -> C.Size {\n\
             return bundle.c_size\n\
         }\n\
         func replace_bundle_size(\n\
             bundle: ScalarBundle,\n\
             replacement: C.Size\n\
         ) -> ScalarBundle {\n\
             var copy = bundle\n\
             copy.c_size = replacement\n\
             return copy\n\
         }\n\
         func merge_c_size(\n\
             condition: Bool,\n\
             old: C.Size,\n\
             replacement: C.Size\n\
         ) -> C.Size {\n\
             var value = old\n\
             if condition { value = replacement }\n\
             return value\n\
         }\n",
    )
    .expect("the target-scalar source should parse");

    let c_chunks = [ModuleSyntaxInput::new(11, c.module())];
    let posix_chunks = [ModuleSyntaxInput::new(17, posix.module())];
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
    .expect("all target integer literals should pass selected-target checking");
    let generic = lower_checked_program(&checked)
        .expect("target integer types and mathematical values should lower generically");

    monomorphize_lir(&generic)
        .expect("the three target integer identities should seal before LLVM lowering")
}

fn host_supports_initial_target_integers() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some() && target.posix_abi().is_some()
}
