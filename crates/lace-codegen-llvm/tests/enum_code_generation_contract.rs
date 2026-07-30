//! Black-box contracts for private enum lowering at the LLVM boundary.
//!
//! Sealed monomorphic LIR already decides nominal identity, case identity,
//! exhaustive best-match selection, and grouped control-flow destinations.
//! LLVM may privately choose how to encode those facts. These tests observe
//! verified textual and object artifacts without freezing a tag width, numeric
//! tag value, case-product offset, foreign ABI, or stable aggregate layout.
//! Payload tests instead require construction, exact-case extraction, logical
//! Unit preservation, and nominal separation to survive verified artifacts.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_ir::{
    lower_checked_program, monomorphize_lir, MonomorphicLIRFunction, MonomorphicLIRProgram,
};
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
    PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

const HOSTED_ENUM_FIXTURE: &str =
    include_str!("../../../tests/fixtures/compiler/executable/payload-free-enum-match.lace");
const HOSTED_PAYLOAD_ENUM_FIXTURE: &str =
    include_str!("../../../tests/fixtures/compiler/executable/enum-payload-match.lace");

#[test]
fn payload_free_enum_fixture_forms_verified_textual_and_object_artifacts() {
    let program = monomorphic_program_with_prelude(HOSTED_ENUM_FIXTURE);
    let llvm_ir = generate_llvm_ir(&program);
    assert_eq!(
        generate_llvm_ir(&program),
        llvm_ir,
        "private enum layout and switch presentation should be deterministic"
    );
    let object = generate_object(&program);

    let relay =
        llvm_function_definition(&llvm_ir, function_named(&program, "relay").linkage_name());
    let relay_header = relay
        .lines()
        .next()
        .expect("an LLVM function definition has a header");
    let enum_type = llvm_return_type(relay_header);
    assert!(
        relay_header.contains(&format!("({enum_type} %value)")),
        "one private enum carrier should cross the internal parameter and return boundary:\n{relay}"
    );
    assert!(
        relay
            .lines()
            .any(|line| line.contains("ret ") && line.contains("%value")),
        "relaying an enum should return the exact received carrier:\n{relay}"
    );

    for name in ["classifyExpression", "classifyStatement"] {
        let definition =
            llvm_function_definition(&llvm_ir, function_named(&program, name).linkage_name());
        assert!(
            definition.lines().any(|line| line.contains("switch i")),
            "`{name}` should lower its complete logical selection to one LLVM switch:\n{definition}"
        );
    }

    for name in ["choose", "selectDirection"] {
        let definition =
            llvm_function_definition(&llvm_ir, function_named(&program, name).linkage_name());
        assert!(
            definition.lines().any(|line| line.contains(" = phi ")),
            "`{name}` should materialize its enum-valued join as one LLVM phi:\n{definition}"
        );
    }

    let observe_match = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "observeMatch").linkage_name(),
    );
    assert!(
        observe_match.contains("switch i")
            && observe_match.contains("ret void")
            && !observe_match.contains(" = phi "),
        "a Unit-valued match should retain selection while erasing its result payload:\n\
         {observe_match}"
    );

    let make_compass = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "makeCompass").linkage_name(),
    );
    let inspect_compass = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "inspectCompass").linkage_name(),
    );
    assert!(
        make_compass
            .lines()
            .any(|line| line.contains("insertvalue")),
        "enum values should enter nested tuple and struct storage:\n{make_compass}"
    );
    assert!(
        inspect_compass
            .lines()
            .any(|line| line.contains("extractvalue")),
        "nested enum values should leave tuple and struct storage:\n{inspect_compass}"
    );
    for name in ["redirect", "replacePair"] {
        let definition =
            llvm_function_definition(&llvm_ir, function_named(&program, name).linkage_name());
        assert!(
            definition.lines().any(|line| line.contains("insertvalue")),
            "`{name}` should rebuild a copied aggregate with one enum value:\n{definition}"
        );
    }
    assert!(
        !object.is_empty(),
        "the complete enum value graph should form host object code"
    );
}

#[test]
fn payload_enum_fixture_forms_verified_textual_and_object_artifacts() {
    let program = monomorphic_program_with_prelude(HOSTED_PAYLOAD_ENUM_FIXTURE);
    let llvm_ir = generate_llvm_ir(&program);
    assert_eq!(
        generate_llvm_ir(&program),
        llvm_ir,
        "private payload layout and extraction presentation should be deterministic"
    );

    let parse_digit = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "parseDigit").linkage_name(),
    );
    assert!(
        parse_digit.contains("insertvalue") && !parse_digit.contains("alloca"),
        "constructing either result should assemble an SSA enum carrier:\n{parse_digit}"
    );

    for name in [
        "digitValue",
        "failureCode",
        "failedAboveDigits",
        "selectValue",
    ] {
        let definition =
            llvm_function_definition(&llvm_ir, function_named(&program, name).linkage_name());
        assert!(
            definition.contains("switch i") && definition.contains("extractvalue"),
            "`{name}` should select and extract an exact requested payload:\n{definition}"
        );
    }

    let digit_marker = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "digitMarker").linkage_name(),
    );
    assert_eq!(
        digit_marker.matches("extractvalue").count(),
        1,
        "a direct Unit payload remains logical and needs only tag extraction:\n{digit_marker}"
    );
    assert!(
        digit_marker.contains("ret void") && !digit_marker.contains(" = phi "),
        "a Unit match result should remain erased after exact-case selection:\n{digit_marker}"
    );

    for name in ["wrap", "unwrap"] {
        let definition =
            llvm_function_definition(&llvm_ir, function_named(&program, name).linkage_name());
        assert!(
            definition.contains("insertvalue") || definition.contains("extractvalue"),
            "`{name}` should carry a payload enum through its enclosing enum:\n{definition}"
        );
    }
    assert!(
        !generate_object(&program).is_empty(),
        "the complete payload value graph should form host object code"
    );
}

#[test]
fn impossible_recursive_payload_metadata_does_not_demand_an_llvm_layout() {
    let program = monomorphic_program_with_prelude(
        "enum Impossible {}\n\
         enum Recursive { case Again(Recursive, Impossible) }\n\
         enum Envelope {\n\
             case Dead(Tuple<Recursive, Unit>, Impossible)\n\
             case Empty\n\
         }\n\
         func makeEnvelope() -> Envelope { return Envelope.Empty() }\n",
    );

    let recursive = program
        .enum_definitions()
        .iter()
        .find(|definition| definition.display_name() == "Recursive")
        .expect("impossible payload metadata retains the recursive definition");
    assert!(
        !recursive.requires_runtime_layout(),
        "metadata-only recursive products must not request physical storage"
    );
    assert!(
        program
            .tuple_types()
            .iter()
            .any(|tuple| !tuple.requires_runtime_layout()),
        "the impossible payload's structural product should remain metadata-only"
    );
    let llvm_ir = generate_llvm_ir(&program);
    let recursive_llvm_definition = format!("%lace.enum.{} = type", recursive.id().index());
    assert!(
        !llvm_ir.contains(&recursive_llvm_definition),
        "metadata-only recursive nominal sums should have no LLVM carrier:\n{llvm_ir}"
    );
    assert!(!generate_object(&program).is_empty());
}

#[test]
fn logical_switches_receive_only_a_backend_unreachable_physical_default() {
    let program = monomorphic_program_with_prelude(HOSTED_ENUM_FIXTURE);
    let llvm_ir = generate_llvm_ir(&program);
    let classify = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "classifyExpression").linkage_name(),
    );

    assert_eq!(
        classify
            .lines()
            .filter(|line| line.contains("switch i"))
            .count(),
        1,
        "one complete logical switch should remain one physical switch:\n{classify}"
    );
    assert!(
        classify.contains("unreachable"),
        "LLVM's mandatory default should target a backend-only unreachable block:\n{classify}"
    );
    assert!(
        !classify.contains("default"),
        "a backend invalid-tag edge must not become a source-level fallback arm:\n{classify}"
    );

    assert_eq!(
        classify.matches("label %lace.enum.group.0.2").count(),
        2,
        "both fallback tags should target one private case-group trampoline:\n{classify}"
    );
    let fallback_trampoline = llvm_basic_block(classify, "lace.enum.group.0.2");
    assert_eq!(
        fallback_trampoline
            .lines()
            .filter(|line| line.trim_start().starts_with("br label "))
            .count(),
        1,
        "the grouped fallback should contribute one physical edge to its LIR arm:\n\
         {fallback_trampoline}"
    );
}

#[test]
fn equal_shaped_enums_keep_distinct_private_nominal_carriers() {
    let program = monomorphic_program_with_prelude(
        "enum Left { case First(Int32); case Second(Bool) }\n\
         enum Right { case First(Int32); case Second(Bool) }\n\
         func relayLeft(value: Left) -> Left { return value }\n\
         func relayRight(value: Right) -> Right { return value }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let left = llvm_return_type(llvm_function_header(
        &llvm_ir,
        function_named(&program, "relayLeft").linkage_name(),
    ));
    let right = llvm_return_type(llvm_function_header(
        &llvm_ir,
        function_named(&program, "relayRight").linkage_name(),
    ));

    assert_ne!(
        left, right,
        "equal case counts must not collapse distinct sealed enum owners:\n{llvm_ir}"
    );
    assert!(!generate_object(&program).is_empty());
}

#[test]
fn an_empty_enum_path_is_grounded_unreachable_without_a_switch_or_return_value() {
    let program = monomorphic_program_with_prelude(HOSTED_ENUM_FIXTURE);
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let absurd =
        llvm_function_definition(&llvm_ir, function_named(&program, "absurd").linkage_name());

    assert!(absurd.lines().any(|line| line.trim() == "unreachable"));
    assert!(
        !absurd.contains("switch ") && !absurd.contains("ret "),
        "an empty-enum function must not invent a case, successor, or result:\n{absurd}"
    );
    assert!(
        !object.is_empty(),
        "a module containing grounded empty-enum divergence should form object code"
    );

    for name in ["absurdBox", "absurdTuple"] {
        let definition =
            llvm_function_definition(&llvm_ir, function_named(&program, name).linkage_name());
        assert!(
            definition.contains("extractvalue")
                && definition.contains("unreachable")
                && !definition.contains("switch ")
                && !definition.contains("ret "),
            "`{name}` should project contained empty-enum evidence without fabricating a value:\n\
             {definition}"
        );
    }
}

fn generate_llvm_ir(program: &MonomorphicLIRProgram) -> String {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::TextualLLVMIR)
        .expect("supported enums should lower to verified textual LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm_ir) = artifact else {
        unreachable!("a textual LLVM request returned object code")
    };
    llvm_ir
}

fn generate_object(program: &MonomorphicLIRProgram) -> Vec<u8> {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::ObjectCode)
        .expect("supported enums should lower to verified host object code");
    let TargetArtifact::ObjectCode(object) = artifact else {
        unreachable!("an object-code request returned textual LLVM IR")
    };
    object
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

fn llvm_return_type(header: &str) -> &str {
    header
        .strip_prefix("define ")
        .and_then(|suffix| suffix.split_once(" @"))
        .map(|(return_type, _)| return_type)
        .unwrap_or_else(|| panic!("expected an ordinary LLVM definition header: `{header}`"))
}

fn llvm_basic_block<'ir>(function: &'ir str, name: &str) -> &'ir str {
    let header = format!("\n{name}:");
    let start = function
        .find(&header)
        .map(|start| start + 1)
        .unwrap_or_else(|| panic!("LLVM function should define block `{name}`:\n{function}"));
    let block = &function[start..];
    let end = block.find("\n\n").unwrap_or(block.len());
    &block[..end]
}

fn monomorphic_program_with_prelude(source: &str) -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let prelude_source = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_source = sources.add_source("enum-hosted-code-generation-contract.lace", source);
    let prelude = parse_module(&sources, prelude_source);
    let user = parse_module(&sources, user_source);
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the embedded prelude and hosted enum source should check");
    let generic =
        lower_checked_program(&checked).expect("supported enums should lower to generic LIR");
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "supported enums should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}

fn parse_module(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == name)
        .unwrap_or_else(|| panic!("expected one monomorphic function named `{name}`"))
}
