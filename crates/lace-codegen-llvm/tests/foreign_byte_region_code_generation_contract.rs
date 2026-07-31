//! LLVM adapter contracts for call-scoped C byte regions.
//!
//! The foreign ABI needs contiguous bytes, while fixed Arrays remain ordinary
//! representation-independent Lace values. This test deliberately inspects
//! textual LLVM to ensure the adapter copies logical bytes individually. A
//! whole `[N x i8]` load or store would accidentally turn the current private
//! Array carrier into a cross-layer layout contract.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    dump_monomorphic_lir, lower_checked_program, monomorphize_lir, GenericLIRProgram,
    MonomorphicLIRProgram,
};
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticProgramInput, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;
use lace_target::{resolve_target, Target};

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");
const C_SOURCE: &str = include_str!("../../../stdlib/c.lace");
const SOURCE: &str = "import C\n\
foreign(\"C\", symbol: \"lace_mutate\")\n\
unsafe func mutate(into bytes: C.MutableByteRegion) -> C.Int;\n\
foreign(\"C\", symbol: \"lace_mixed_regions\")\n\
unsafe func mixed_regions(\n\
    prefix prefix_value: Unit,\n\
    first first_region: C.MutableByteRegion,\n\
    marker marker_value: C.Int,\n\
    second second_region: C.ReadOnlyByteRegion,\n\
    suffix suffix_value: Unit);\n\
foreign(\"C\", symbol: \"lace_loop_region\")\n\
unsafe func loop_region(into bytes: C.MutableByteRegion);\n\
foreign(\"C\", symbol: \"lace_string_region\")\n\
unsafe func inspect_string(from bytes: C.ReadOnlyByteRegion) -> C.Int;\n\
func adapt(bytes: inout Array<4, Byte>, start: Int, count: Int) -> C.Int {\n\
    return unsafe mutate(into: C.mutable_byte_region(\n\
        into: inout bytes, starting_at: start, count: count))\n\
}\n\
func adapt_empty(bytes: inout Array<0, Byte>) -> C.Int {\n\
    return unsafe mutate(into: C.mutable_byte_region(\n\
        into: inout bytes, starting_at: 0, count: 0))\n\
}\n\
func adapt_mixed(\n\
    first: inout Array<4, Byte>,\n\
    second: Array<4, Byte>,\n\
    marker: C.Int) {\n\
    unsafe mixed_regions(\n\
        prefix: (),\n\
        first: C.mutable_byte_region(\n\
            into: inout first, starting_at: 0, count: 4),\n\
        marker: marker,\n\
        second: C.read_only_byte_region(\n\
            from: second, starting_at: 4, count: 0),\n\
        suffix: ())\n\
}\n\
func generic_region<N: Int>(bytes: inout Array<N, Byte>) -> C.Int {\n\
    return unsafe mutate(into: C.mutable_byte_region(\n\
        into: inout bytes, starting_at: 0, count: 0))\n\
}\n\
func instantiate_generic(bytes: Array<4, Byte>) -> C.Int {\n\
    var mutable_bytes = bytes\n\
    return generic_region<4>(inout mutable_bytes)\n\
}\n\
func loop_call(bytes: inout Array<4, Byte>, condition: Bool) {\n\
    while condition {\n\
        unsafe loop_region(into: C.mutable_byte_region(\n\
            into: inout bytes, starting_at: 0, count: 4))\n\
    }\n\
}\n\
func adapt_string(text: String, start: Int, count: Int) -> C.Int {\n\
    return unsafe inspect_string(from: C.read_only_byte_region(\n\
        from: text, starting_at: start, count: count))\n\
}\n\
func adapt_string_literal() -> C.Int {\n\
    return unsafe inspect_string(from: C.read_only_byte_region(\n\
        from: \"A\\0é\", starting_at: 1, count: 3))\n\
}\n";

#[test]
fn region_adapter_marshals_logical_bytes_without_aggregate_layout_copies() {
    let llvm = generate_llvm();

    assert!(
        llvm.contains("extractvalue [4 x i8]"),
        "positive Array spill should extract logical bytes:\n{llvm}",
    );
    assert!(
        llvm.contains("store i8"),
        "positive Array spill should store individual bytes:\n{llvm}",
    );
    assert!(
        llvm.contains("load i8"),
        "mutable normal-return writeback should load individual bytes:\n{llvm}",
    );
    assert!(
        llvm.contains("insertvalue [4 x i8]"),
        "mutable normal-return writeback should rebuild the logical Array:\n{llvm}",
    );
    assert!(
        !llvm.contains("store [4 x i8]"),
        "the adapter must not spill the private Array carrier wholesale:\n{llvm}",
    );
    assert!(
        !llvm.contains("load [4 x i8]"),
        "the adapter must not reload the private Array carrier wholesale:\n{llvm}",
    );
    assert!(
        llvm.contains("alloca [1 x i8]"),
        "a zero extent should still own one stable address-only carrier:\n{llvm}",
    );
}

#[test]
fn mixed_regions_expand_in_logical_parameter_order_with_unit_erasure() {
    let llvm = generate_llvm();

    assert!(
        llvm.contains("declare void @lace_mixed_regions(ptr, i64, i32, ptr, i64)"),
        "Unit slots should erase while each region expands to address/count in place:\n{llvm}",
    );
}

#[test]
fn generic_extent_is_discharged_during_specialization() {
    let sealed = sealed_program();
    let dump = dump_monomorphic_lir(&sealed);

    assert!(
        dump.contains("known(0, 0)"),
        "specializing generic_region at N=4 should discharge its retained bounds:\n{dump}",
    );
}

#[test]
fn a_region_call_in_a_loop_uses_entry_allocated_scratch() {
    let sealed = sealed_program();
    let linkage = sealed
        .functions()
        .iter()
        .find(|function| function.display_name() == "loop_call")
        .expect("the sealed fixture should retain loop_call")
        .linkage_name()
        .to_owned();
    let llvm = generate_llvm_for(&sealed);
    let loop_start = llvm
        .lines()
        .enumerate()
        .find_map(|(line, text)| {
            (text.starts_with("define ") && text.contains(&linkage)).then_some(line)
        })
        .expect("LLVM should define the source loop_call function");
    let loop_body = llvm
        .lines()
        .skip(loop_start)
        .take_while(|line| *line != "}")
        .collect::<Vec<_>>()
        .join("\n");
    let scratch = loop_body
        .find(".scratch = alloca [4 x i8]")
        .expect("the loop region should own one scratch allocation");
    let loop_header = loop_body
        .find("while")
        .expect("the source while should retain an LLVM loop block");
    assert!(
        scratch < loop_header,
        "scratch must be allocated in the entry before the loop can iterate:\n{loop_body}",
    );
    assert_eq!(
        loop_body.matches(".scratch = alloca [4 x i8]").count(),
        1,
        "one exact call site should reuse one entry slot across iterations:\n{loop_body}",
    );
}

#[test]
fn string_regions_use_the_descriptor_without_array_scratch_or_writeback() {
    let sealed = sealed_program();
    let linkage = sealed
        .functions()
        .iter()
        .find(|function| function.display_name() == "adapt_string")
        .expect("the sealed fixture should retain adapt_string")
        .linkage_name()
        .to_owned();
    let llvm = generate_llvm_for(&sealed);
    let function_start = llvm
        .lines()
        .enumerate()
        .find_map(|(line, text)| {
            (text.starts_with("define ") && text.contains(&linkage)).then_some(line)
        })
        .expect("LLVM should define the transported String adapter");
    let function_body = llvm
        .lines()
        .skip(function_start)
        .take_while(|line| *line != "}")
        .collect::<Vec<_>>()
        .join("\n");

    assert!(
        llvm.contains("declare i32 @lace_string_region(ptr, i64)"),
        "the String region should use the existing pointer/count ABI:\n{llvm}",
    );
    assert!(
        function_body.contains("extractvalue { ptr, i64 }")
            && function_body.contains("lace.foreign.region")
            && function_body.contains(".available"),
        "the runtime guard and address should derive from the String descriptor:\n{function_body}",
    );
    assert!(
        !function_body.contains(".scratch") && !function_body.contains("alloca"),
        "String regions must not allocate, spill, reload, or publish Array scratch:\n{function_body}",
    );
}

fn generate_llvm() -> String {
    let sealed = sealed_program();
    generate_llvm_for(&sealed)
}

fn generate_llvm_for(sealed: &MonomorphicLIRProgram) -> String {
    let artifact = generate_target_artifact_with_llvm(sealed, TargetArtifactFormat::TextualLLVMIR)
        .expect("the region fixture should generate verified LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        panic!("a textual LLVM request should not return object code")
    };
    llvm
}

fn sealed_program() -> MonomorphicLIRProgram {
    let generic = lower_source(SOURCE);
    monomorphize_lir(&generic).expect("the region fixture should seal as monomorphic LIR")
}

fn lower_source(source: &str) -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the standard prelude should parse");
    let core = parse_plain_module(&mut sources, "<lace-core>", CORE_SOURCE)
        .expect("the compiler-distributed Core source should parse");
    let c = parse_plain_module(&mut sources, "<lace-c>", C_SOURCE)
        .expect("the compiler-distributed C source should parse");
    let primary = parse_plain_module(&mut sources, "foreign-byte-region-codegen.lace", source)
        .expect("the region backend fixture should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let c_chunks = [ModuleSyntaxInput::new(0, c.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::Core,
            LogicalModuleSyntaxInput::new("Core", &core_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        ),
    ];
    let known = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::Core, "Core"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
    ];
    let available = [EnvironmentModuleRole::Core, EnvironmentModuleRole::C];
    let checked = check_semantic_program(
        lace_sema::KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            resolve_target(Target::Host),
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known)
        .with_available_environment_modules(&available)
        .with_automatic_environment_imports(&[EnvironmentModuleRole::Core]),
    )
    .expect("the authentic region backend fixture should pass semantic checking");
    lower_checked_program(&checked).expect("the region fixture should lower to generic LIR")
}
