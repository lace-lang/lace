//! Checked struct runtime readiness at the generic-LIR publication boundary.
//!
//! Semantic checking deliberately accepts more nominal runtime meaning than
//! generic LIR can preserve. Runtime-ready structs now publish complete nominal
//! definitions, while a valid struct whose terminal field type is not yet
//! lowerable returns a structured capability error. Neither path fabricates a
//! source-language restriction or exposes a partial program.
//!
//! Runtime-readiness gaps are transitive through by-value fields and structural
//! tuple elements. Several root structs can therefore lead to the same
//! unsupported leaf contained by one terminal field. The boundary diagnoses
//! that terminal source fact once, using its retained field annotation and leaf
//! type instead of repeating one error per traversal.
//!

use lace_ir::{lower_checked_program, GenericLIRDeclarationKind};
use lace_sema::{check_module, CheckedProgram};

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;

#[test]
fn a_runtime_ready_struct_publishes_one_complete_nominal_definition() {
    let checked = checked_program(
        "struct Point {\n\
             let x: Int32\n\
             let y: Int32\n\
         }\n",
    );

    let lir = lower_checked_program(&checked)
        .expect("a runtime-ready nominal definition should enter generic LIR");
    let [definition] = lir.struct_definitions() else {
        panic!("one source struct should publish one nominal definition");
    };
    let [x, y] = definition.fields() else {
        panic!("the complete Point field sequence should be retained");
    };
    let declaration = lir
        .declaration(definition.declaration())
        .expect("the nominal declaration should resolve");

    assert_eq!(
        declaration.kind(),
        GenericLIRDeclarationKind::Struct(definition.id())
    );
    assert_eq!([x.name(), y.name()], ["x", "y"]);
}

#[test]
fn transitive_unsupported_readiness_diagnoses_each_terminal_field_once() {
    let checked = checked_program(
        "struct Payload {\n\
             let value: Int\n\
         }\n\
         struct Ready {\n\
             let value: Int32\n\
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
        "generic LIR cannot represent a runtime type contained by a struct field"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this field contains runtime type `Int`, which is outside the current generic-LIR runtime vocabulary"
    );
    assert_eq!(
        diagnostic.primary().span(),
        terminal_field.annotation_span()
    );
}

#[test]
fn tuple_transparent_gaps_diagnose_the_contained_leaf_at_its_owning_field_once() {
    let checked = checked_program(
        "struct Payload {\n\
             let values: Tuple<Int32, Tuple<Unit, Int>>\n\
         }\n\
         struct First { let payload: Payload }\n\
         struct Second { let payload: Payload }\n",
    );
    let terminal_field = &struct_named(&checked, "Payload").fields()[0];

    let error = lower_checked_program(&checked)
        .expect_err("an unsupported tuple element must prevent LIR publication");
    let [diagnostic] = error.diagnostics() else {
        panic!("all tuple-transparent paths should converge on one field diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent a runtime type contained by a struct field"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this field contains runtime type `Int`, which is outside the current generic-LIR runtime vocabulary"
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
    check_module(module.kernel_input(), module.module())
        .expect("the struct fixture should pass semantic analysis")
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse("struct-runtime-lowering-boundary.lace", text)
}
