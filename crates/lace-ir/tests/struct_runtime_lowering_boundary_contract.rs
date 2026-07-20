//! Checked struct runtime readiness at the generic-LIR publication boundary.
//!
//! Semantic checking deliberately accepts more nominal runtime meaning than
//! generic LIR can currently preserve. These contracts keep that division of
//! responsibility observable: a runtime-ready struct and a valid struct whose
//! terminal field type is not yet lowerable both return structured capability
//! errors. Neither case panics or exposes a partial [`lace_ir::GenericLIRProgram`].
//!
//! Runtime-readiness gaps are transitive through by-value fields. Several root
//! structs can therefore lead to the same unsupported terminal field. The
//! boundary diagnoses that terminal source fact once, using its retained field
//! annotation and checked type instead of repeating one error per traversal.
//!

use lace_ir::lower_checked_program;
use lace_literate::TokenRange;
use lace_sema::{check_module, CheckedProgram};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn a_runtime_ready_struct_returns_a_structured_capability_error() {
    let checked = checked_program(
        "struct Point {\n\
             let x: Int32\n\
             let y: Int32\n\
         }\n",
    );

    let error = lower_checked_program(&checked)
        .expect_err("a nominal definition must not be omitted from published generic LIR");

    let [diagnostic] = error.diagnostics() else {
        panic!("one ready struct should produce one focused lowering diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "generic LIR does not yet represent nominal struct definitions"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "struct `Point` is runtime-ready but cannot yet be lowered"
    );
    assert_eq!(
        diagnostic.primary().span(),
        struct_named(&checked, "Point").name_span()
    );
}

#[test]
fn transitive_unsupported_readiness_diagnoses_each_terminal_field_once() {
    let checked = checked_program(
        "struct Payload {\n\
             let value: Int\n\
         }\n\
         struct First {\n\
             let payload: Payload\n\
         }\n\
         struct Second {\n\
             let payload: Payload\n\
         }\n",
    );
    let terminal_field = &struct_named(&checked, "Payload").fields()[0];

    let error = lower_checked_program(&checked)
        .expect_err("an unsupported terminal field type must prevent LIR publication");

    let [diagnostic] = error.diagnostics() else {
        panic!("three transitive gaps should converge on one terminal-field diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent a struct field's runtime type"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "field type `Int` is outside the current generic-LIR runtime vocabulary"
    );
    assert_eq!(
        diagnostic.primary().span(),
        terminal_field.annotation_span()
    );
}

fn struct_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program lace_sema::StructDefinition {
    program
        .structs()
        .definitions()
        .find(|definition| definition.name() == expected_name)
        .expect("the checked fixture should retain the requested struct definition")
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(&module).expect("the struct fixture should pass semantic analysis")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("struct-runtime-lowering-boundary.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}
