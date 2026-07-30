//! Checked struct runtime readiness at the generic-LIR publication boundary.
//!
//! Runtime-ready structs publish complete nominal definitions without selecting
//! physical layout. Ordinary Lace Int is one admitted leaf, including through
//! nominal and structural-tuple containment.
//!
//! The contracts below keep this boundary honest across direct, transitive, and
//! tuple-mediated uses rather than preserving an obsolete unsupported sentinel.
//!

use lace_ir::{
    lower_checked_program, GenericLIRBuiltinType, GenericLIRCompileTimeTermKind,
    GenericLIRConcreteValue, GenericLIRDeclarationKind, GenericLIRProgram, GenericLIRType,
};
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
fn transitive_int_fields_publish_every_complete_nominal_definition() {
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
    let lir = lower_checked_program(&checked)
        .expect("transitively contained Int fields should enter generic LIR");
    assert_eq!(lir.struct_definitions().len(), 4);
    let payload = &lir.struct_definitions()[0];
    assert_builtin_int(&lir, payload.fields()[0].declared_type());
}

#[test]
fn tuple_containment_preserves_nested_int_as_runtime_data() {
    let checked = checked_program(
        "struct Payload {\n\
             let values: Tuple<Int32, Tuple<Unit, Int>>\n\
         }\n\
         struct First { let payload: Payload }\n\
         struct Second { let payload: Payload }\n",
    );
    let lir =
        lower_checked_program(&checked).expect("nested tuple Int fields should enter generic LIR");
    let payload = &lir.struct_definitions()[0];
    assert_type_tree_contains_int(&lir, payload.fields()[0].declared_type());
}

fn assert_builtin_int(program: &GenericLIRProgram, type_: GenericLIRType) {
    assert!(matches!(
        program
            .term(type_.term())
            .expect("the checked field type should resolve")
            .kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Int
        ))
    ));
}

fn assert_type_tree_contains_int(program: &GenericLIRProgram, type_: GenericLIRType) {
    let term = program
        .term(type_.term())
        .expect("the tuple field type should resolve");
    match term.kind() {
        GenericLIRCompileTimeTermKind::TupleType { elements } => {
            assert!(
                elements
                    .iter()
                    .copied()
                    .any(|element| type_tree_contains_int(program, element)),
                "the nested tuple should retain its ordinary Int leaf",
            );
        }
        _ => panic!("the Payload field should retain structural tuple shape"),
    }
}

fn type_tree_contains_int(program: &GenericLIRProgram, type_: GenericLIRType) -> bool {
    match program
        .term(type_.term())
        .expect("a nested tuple type should resolve")
        .kind()
    {
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Int,
        )) => true,
        GenericLIRCompileTimeTermKind::TupleType { elements } => elements
            .iter()
            .copied()
            .any(|element| type_tree_contains_int(program, element)),
        _ => false,
    }
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect("the struct fixture should pass semantic analysis")
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse("struct-runtime-lowering-boundary.lace", text)
}
