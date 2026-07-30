//! Black-box contracts for lowering sealed nominal products into LLVM.
//!
//! Hosted execution can prove construction, calls, nested functional update,
//! and copy independence. LLVM text is needed for the two representation facts
//! those source observations cannot distinguish: equal empty products must keep
//! distinct identified types, and a logical Unit field must retain a valid
//! zero-sized storage position rather than becoming an illegal `void` field or
//! disappearing and shifting later ordinals.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_ir::{
    lower_checked_program, monomorphize_lir, MonomorphicLIRFunction, MonomorphicLIRProgram,
    MonomorphicLIRType,
};
use lace_literate::TokenRange;
use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
    PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

const HOSTED_VALUE_COPY_FIXTURE: &str =
    include_str!("../../../tests/fixtures/compiler/executable/struct-value-copy.lace");

#[test]
fn hosted_value_copy_fixture_forms_textual_and_object_artifacts() {
    let program = monomorphic_program_with_prelude(HOSTED_VALUE_COPY_FIXTURE);
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);

    assert_eq!(program.struct_definitions().len(), 4);
    assert!(llvm_ir.contains("insertvalue"), "{llvm_ir}");
    assert!(llvm_ir.contains("extractvalue"), "{llvm_ir}");
    assert!(
        !object.is_empty(),
        "a nested nominal value graph should form host object code"
    );

    let package_type = llvm_return_type(llvm_function_header(
        &llvm_ir,
        function_named(&program, "make").linkage_name(),
    ));
    for name in ["relay", "replace"] {
        let header = llvm_function_header(&llvm_ir, function_named(&program, name).linkage_name());
        assert_eq!(llvm_return_type(header), package_type, "{header}");
        assert!(
            header.contains(&format!("({package_type} ")),
            "`{name}` should receive the same identified Package type it returns: {header}"
        );
    }

    let replace =
        llvm_function_definition(&llvm_ir, function_named(&program, "replace").linkage_name());
    assert!(
        replace.lines().any(|line| line.contains("insertvalue")),
        "nested functional replacement should rebuild aggregate values:\n{replace}"
    );
}

#[test]
fn applied_generic_products_keep_distinct_nominal_llvm_types() {
    let program = monomorphic_program(
        "struct Pair<First, Second> {\n\
             var first: First\n\
             var second: Second\n\
         }\n\
         struct Marked<Value> {\n\
             let marker: Unit\n\
             let value: Value\n\
         }\n\
         struct Tag<Phantom> {}\n\
         func relay_forward(value: Pair<Int32, Bool>) -> Pair<Int32, Bool> { return value }\n\
         func relay_swapped(value: Pair<Bool, Int32>) -> Pair<Bool, Int32> { return value }\n\
         func relay_marked(value: Marked<Pair<Int32, Bool>>) -> Marked<Pair<Int32, Bool>> {\n\
             return value\n\
         }\n\
         func relay_int_tag(value: Tag<Int32>) -> Tag<Int32> { return value }\n\
         func relay_bool_tag(value: Tag<Bool>) -> Tag<Bool> { return value }\n",
    );
    let forward = function_named(&program, "relay_forward");
    let swapped = function_named(&program, "relay_swapped");
    let MonomorphicLIRType::Struct(forward_id) = forward.return_type() else {
        panic!("the forward Pair application should seal as a nominal type")
    };
    let MonomorphicLIRType::Struct(swapped_id) = swapped.return_type() else {
        panic!("the swapped Pair application should seal as a nominal type")
    };
    assert_ne!(
        forward_id, swapped_id,
        "applied definitions need stable instance-owned identities before LLVM"
    );
    assert_eq!(
        program
            .struct_definition(forward_id)
            .expect("the forward Pair identity should resolve")
            .fields()
            .iter()
            .map(|field| field.type_())
            .collect::<Vec<_>>(),
        vec![MonomorphicLIRType::Int32, MonomorphicLIRType::Bool],
    );
    assert_eq!(
        program
            .struct_definition(swapped_id)
            .expect("the swapped Pair identity should resolve")
            .fields()
            .iter()
            .map(|field| field.type_())
            .collect::<Vec<_>>(),
        vec![MonomorphicLIRType::Bool, MonomorphicLIRType::Int32],
    );

    let llvm_ir = generate_llvm_ir(&program);
    let forward_type = llvm_return_type(llvm_function_header(&llvm_ir, forward.linkage_name()));
    let swapped_type = llvm_return_type(llvm_function_header(&llvm_ir, swapped.linkage_name()));
    assert_ne!(
        forward_type, swapped_type,
        "distinct applied nominal identities must not collapse by equal source declaration"
    );
    assert_eq!(identified_type_body(&llvm_ir, forward_type), "{ i32, i1 }");
    assert_eq!(identified_type_body(&llvm_ir, swapped_type), "{ i1, i32 }");

    let marked_type = llvm_return_type(llvm_function_header(
        &llvm_ir,
        function_named(&program, "relay_marked").linkage_name(),
    ));
    let marked_body = identified_type_body(&llvm_ir, marked_type);
    assert!(
        marked_body.contains("{}") && marked_body.contains(forward_type),
        "a nested generic application should retain stored Unit and its exact Pair instance: {marked_body}"
    );
    let int_tag = function_named(&program, "relay_int_tag");
    let bool_tag = function_named(&program, "relay_bool_tag");
    let MonomorphicLIRType::Struct(int_tag_id) = int_tag.return_type() else {
        panic!("Tag<Int32> should seal as an exact nominal application")
    };
    let MonomorphicLIRType::Struct(bool_tag_id) = bool_tag.return_type() else {
        panic!("Tag<Bool> should seal as an exact nominal application")
    };
    assert_ne!(
        int_tag_id, bool_tag_id,
        "equal-shaped applied definitions remain nominally distinct before LLVM"
    );
    let int_tag_type = llvm_return_type(llvm_function_header(&llvm_ir, int_tag.linkage_name()));
    let bool_tag_type = llvm_return_type(llvm_function_header(&llvm_ir, bool_tag.linkage_name()));
    assert_ne!(
        int_tag_type, bool_tag_type,
        "equal empty layouts retain their applied nominal identities"
    );
    assert_eq!(
        identified_type_body(&llvm_ir, int_tag_type),
        "{}",
        "Tag<Int32> remains a zero-field nominal product"
    );
    assert_eq!(
        identified_type_body(&llvm_ir, bool_tag_type),
        "{}",
        "Tag<Bool> remains a zero-field nominal product"
    );
    assert!(!generate_object(&program).is_empty());
}

#[test]
fn equal_empty_products_keep_distinct_identified_llvm_types() {
    let program = monomorphic_program(
        "struct EmptyLeft {}\n\
         struct EmptyRight {}\n\
         func relay_left(value: EmptyLeft) -> EmptyLeft { return value }\n\
         func relay_right(value: EmptyRight) -> EmptyRight { return value }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let left_type = llvm_return_type(llvm_function_header(
        &llvm_ir,
        function_named(&program, "relay_left").linkage_name(),
    ));
    let right_type = llvm_return_type(llvm_function_header(
        &llvm_ir,
        function_named(&program, "relay_right").linkage_name(),
    ));

    assert_ne!(
        left_type, right_type,
        "nominally distinct empty products must not collapse to one LLVM type:\n{llvm_ir}"
    );
    assert_eq!(identified_type_body(&llvm_ir, left_type), "{}");
    assert_eq!(identified_type_body(&llvm_ir, right_type), "{}");
    assert!(!generate_object(&program).is_empty());
}

#[test]
fn forward_nominal_containment_completes_predeclared_llvm_type_bodies() {
    let program = monomorphic_program(
        // `Outer` deliberately precedes the definition used by its field. A
        // one-pass body builder would encounter an incomplete `Inner` here.
        "struct Outer { let inner: Inner }\n\
         struct Inner { let value: Int32 }\n\
         func make_inner(value: Int32) -> Inner { return Inner(value: value) }\n\
         func make_outer(value: Int32) -> Outer {\n\
             return Outer(inner: make_inner(value))\n\
         }\n\
         func read(input: Outer) -> Int32 { return input.inner.value }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let outer_type = llvm_return_type(llvm_function_header(
        &llvm_ir,
        function_named(&program, "make_outer").linkage_name(),
    ));
    let inner_type = llvm_return_type(llvm_function_header(
        &llvm_ir,
        function_named(&program, "make_inner").linkage_name(),
    ));
    let outer_body = identified_type_body(&llvm_ir, outer_type);
    let inner_body = identified_type_body(&llvm_ir, inner_type);

    assert_ne!(outer_type, inner_type);
    assert!(
        outer_body.contains(inner_type),
        "Outer should contain the exact later-declared Inner type: {outer_type} = type {outer_body}"
    );
    assert!(
        inner_body.contains("i32"),
        "the later definition should receive its complete body: {inner_type} = type {inner_body}"
    );
    assert!(!generate_object(&program).is_empty());
}

#[test]
fn a_struct_valued_mutable_local_join_lowers_to_an_aggregate_phi() {
    let program = monomorphic_program(
        "struct Box { var value: Int32 }\n\
         func choose(condition: Bool, left: Box, right: Box) -> Box {\n\
             var selected = left\n\
             if condition { selected = right }\n\
             return selected\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let choose =
        llvm_function_definition(&llvm_ir, function_named(&program, "choose").linkage_name());
    let box_type = llvm_return_type(
        choose
            .lines()
            .next()
            .expect("an LLVM function definition has a header"),
    );
    let phi = choose
        .lines()
        .find(|line| line.contains(&format!(" = phi {box_type} ")))
        .unwrap_or_else(|| {
            panic!("the struct-valued join should lower to one aggregate phi:\n{choose}")
        });

    assert!(
        phi.contains("%left") && phi.contains("%right"),
        "the aggregate phi should merge the exact old and replacement values: {phi}"
    );
    assert!(!generate_object(&program).is_empty());
}

#[test]
fn unit_fields_keep_storage_position_but_erase_projection_and_update_payloads() {
    let program = monomorphic_program(
        "struct UnitFirst { var marker: Unit\n var value: Int32 }\n\
         func make(value: Int32) -> UnitFirst {\n\
             return UnitFirst(marker: (), value: value)\n\
         }\n\
         func read_value(input: UnitFirst) -> Int32 { return input.value }\n\
         func read_marker(input: UnitFirst) -> Unit { return input.marker }\n\
         func replace_marker(input: UnitFirst) -> UnitFirst {\n\
             var copy = input\n\
             copy.marker = ()\n\
             return copy\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let make = llvm_function_definition(&llvm_ir, function_named(&program, "make").linkage_name());
    let unit_first_type = llvm_return_type(
        make.lines()
            .next()
            .expect("an LLVM function definition has a header"),
    );
    let type_body = identified_type_body(&llvm_ir, unit_first_type);
    assert!(
        !type_body.contains("void"),
        "LLVM void is not a legal stored field type: {unit_first_type} = type {type_body}"
    );
    assert!(
        type_body.contains("{}"),
        "the Unit slot should use zero-sized aggregate storage: {unit_first_type} = type {type_body}"
    );
    assert!(
        make.lines().any(|line| {
            line.contains("insertvalue") && line.contains("i32 %value") && line.ends_with(", 1")
        }),
        "the Int32 field after Unit must retain ordinal one:\n{make}"
    );

    let read_value = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "read_value").linkage_name(),
    );
    assert!(
        read_value
            .lines()
            .any(|line| line.contains("extractvalue") && line.ends_with(", 1")),
        "projecting the field after Unit must retain ordinal one:\n{read_value}"
    );

    let read_marker = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "read_marker").linkage_name(),
    );
    assert!(read_marker.starts_with("define void "), "{read_marker}");
    assert!(
        !read_marker.contains("extractvalue"),
        "Unit projection should materialize no meaningful LLVM value:\n{read_marker}"
    );
    assert!(read_marker.lines().any(|line| line.trim() == "ret void"));

    let replace_marker = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "replace_marker").linkage_name(),
    );
    assert!(
        !replace_marker.contains("insertvalue"),
        "replacing Unit should leave the aggregate payload unchanged:\n{replace_marker}"
    );
    assert!(
        replace_marker
            .lines()
            .any(|line| line.trim() == format!("ret {unit_first_type} %input")),
        "a Unit-only update should return its unchanged aggregate input:\n{replace_marker}"
    );
    assert!(!generate_object(&program).is_empty());
}

#[test]
fn a_nonempty_all_unit_product_keeps_its_shape_without_materializing_payloads() {
    let program = monomorphic_program(
        "struct Markers { var first: Unit\n var second: Unit }\n\
         func make() -> Markers { return Markers(first: (), second: ()) }\n\
         func relay(value: Markers) -> Markers { return value }\n\
         func read_first(value: Markers) -> Unit { return value.first }\n\
         func replace_second(value: Markers) -> Markers {\n\
             var copy = value\n\
             copy.second = ()\n\
             return copy\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let make = llvm_function_definition(&llvm_ir, function_named(&program, "make").linkage_name());
    let markers_type = llvm_return_type(
        make.lines()
            .next()
            .expect("an LLVM function definition has a header"),
    );
    let type_body = identified_type_body(&llvm_ir, markers_type);

    assert_eq!(
        type_body, "{ {}, {} }",
        "each logical Unit field should retain one zero-sized physical slot"
    );
    assert!(
        !make.contains("insertvalue"),
        "constructing an all-Unit product should materialize no field payload:\n{make}"
    );
    assert!(
        make.lines()
            .any(|line| line.trim().starts_with(&format!("ret {markers_type} "))),
        "construction should still return the nominal aggregate value:\n{make}"
    );

    let relay =
        llvm_function_definition(&llvm_ir, function_named(&program, "relay").linkage_name());
    assert!(
        relay.starts_with(&format!(
            "define {markers_type} @{}({markers_type} %value)",
            function_named(&program, "relay").linkage_name()
        )),
        "an all-Unit nominal value should remain passable and returnable:\n{relay}"
    );
    assert!(
        relay
            .lines()
            .any(|line| line.trim() == format!("ret {markers_type} %value")),
        "relay should return the exact aggregate input:\n{relay}"
    );

    let read_first = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "read_first").linkage_name(),
    );
    assert!(read_first.starts_with("define void "), "{read_first}");
    assert!(
        !read_first.contains("extractvalue"),
        "projecting Unit should create no LLVM payload:\n{read_first}"
    );

    let replace_second = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "replace_second").linkage_name(),
    );
    assert!(
        !replace_second.contains("insertvalue"),
        "replacing Unit should not materialize a payload:\n{replace_second}"
    );
    assert!(
        replace_second
            .lines()
            .any(|line| line.trim() == format!("ret {markers_type} %value")),
        "a Unit-only update should preserve the aggregate input:\n{replace_second}"
    );
    assert!(!generate_object(&program).is_empty());
}

fn generate_llvm_ir(program: &MonomorphicLIRProgram) -> String {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::TextualLLVMIR)
        .expect("closed nominal products should lower to textual LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm_ir) = artifact else {
        unreachable!("a textual LLVM request returned object code")
    };
    llvm_ir
}

fn generate_object(program: &MonomorphicLIRProgram) -> Vec<u8> {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::ObjectCode)
        .expect("closed nominal products should lower to host object code");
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

fn identified_type_body<'ir>(module: &'ir str, type_name: &str) -> &'ir str {
    let prefix = format!("{type_name} = type ");
    module
        .lines()
        .find_map(|line| line.strip_prefix(&prefix))
        .unwrap_or_else(|| {
            panic!("LLVM module should define identified type `{type_name}`:\n{module}")
        })
}

fn monomorphic_program(source: &str) -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let source_id = sources.add_source("struct-code-generation-contract.lace", source);
    let syntax = parse_module(&sources, source_id);
    let checked = check_module(KernelSyntaxInput::new(kernel.module()), &syntax)
        .expect("nominal code-generation source should check");
    monomorphize_checked_program(&checked)
}

fn monomorphic_program_with_prelude(source: &str) -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let prelude_source = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_source = sources.add_source("struct-hosted-code-generation-contract.lace", source);
    let prelude = parse_module(&sources, prelude_source);
    let user = parse_module(&sources, user_source);
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the embedded prelude and hosted nominal source should check");
    monomorphize_checked_program(&checked)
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

fn monomorphize_checked_program(checked: &lace_sema::CheckedProgram) -> MonomorphicLIRProgram {
    let generic = lower_checked_program(checked)
        .expect("nominal code-generation source should lower to generic LIR");
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "nominal code-generation source should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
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
