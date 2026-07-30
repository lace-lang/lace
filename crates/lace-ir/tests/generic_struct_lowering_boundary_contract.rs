//! Generic struct templates at the Generic-LIR publication boundary.
//!
//! Semantic checking represents one generic nominal template through the
//! ordinary `Generic -> Struct` declaration chain. Generic LIR must preserve
//! that exact decomposition: the source definition and its fields keep one
//! nominal identity, while the template type and field types retain the rigid
//! binder applications needed by later specialization.
//!
//! Aggregate instructions add a second preservation obligation. Their source
//! field identities continue to name the one template, but their value types
//! denote exact applications such as `Pair<Int32, Bool>`. Publication
//! validation must therefore instantiate the template and field contracts
//! against each operation's applied type instead of comparing the operation to
//! binder-bearing terms directly.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_ir::{
    lower_checked_program, GenericLIRBuiltinType, GenericLIRCompileTimeTermKind,
    GenericLIRConcreteValue, GenericLIRDeclarationKind, GenericLIRProgram,
};
use lace_sema::{check_module, CheckedProgram};

#[test]
fn one_binder_bearing_template_preserves_the_generic_to_struct_chain() {
    let lir = lower(
        "struct Pair<First, Second> {\n\
             let first: First\n\
             let second: Second\n\
         }\n",
    );
    let [definition] = lir.struct_definitions() else {
        panic!("one source template should publish one nominal definition");
    };
    let struct_declaration = lir
        .declaration(definition.declaration())
        .expect("the inner struct declaration should resolve");
    let outer_declaration = lir
        .declaration(
            struct_declaration
                .outer_content()
                .expect("a generic struct has one enclosing declaration layer"),
        )
        .expect("the enclosing generic declaration should resolve");
    let GenericLIRDeclarationKind::Generic(generic_id) = outer_declaration.kind() else {
        panic!("the outer declaration layer should be Generic");
    };
    let generic = lir
        .generic(generic_id)
        .expect("the generic declaration should retain its telescope");

    assert_eq!(
        struct_declaration.kind(),
        GenericLIRDeclarationKind::Struct(definition.id())
    );
    assert_eq!(generic.inner_declaration(), definition.declaration());
    let [first_binder, second_binder] = generic.binders() else {
        panic!("Pair should retain its two written type binders");
    };
    let template_term = lir
        .term(definition.type_().term())
        .expect("the template type should retain a program-owned term");
    let GenericLIRCompileTimeTermKind::Specialization {
        declaration,
        arguments,
    } = template_term.kind()
    else {
        panic!("the template type should retain its canonical generic application");
    };
    assert_eq!(declaration.declaration(), outer_declaration.id());
    assert_eq!(arguments.len(), 2);

    for ((argument, field), expected_binder) in arguments
        .iter()
        .zip(definition.fields())
        .zip([first_binder, second_binder])
    {
        let argument = lir
            .term(*argument)
            .expect("a template argument should resolve");
        let field_type = lir
            .term(field.declared_type().term())
            .expect("a template field type should resolve");
        assert!(matches!(
            argument.kind(),
            GenericLIRCompileTimeTermKind::Binder(reference)
                if reference.binder() == *expected_binder
        ));
        assert!(matches!(
            field_type.kind(),
            GenericLIRCompileTimeTermKind::Binder(reference)
                if reference.binder() == *expected_binder
        ));
    }
}

#[test]
fn recursive_lowering_preserves_applied_nominal_terms_inside_tuples() {
    let lir = lower(
        "struct Box<Value> { let value: Value }\n\
         struct Holder<Value> {\n\
             let payload: Tuple<Box<Value>, Tuple<Unit, Box<Tuple<Value, Bool>>>>\n\
         }\n",
    );
    let holder = struct_named(&lir, "Holder");
    let [payload] = holder.fields() else {
        panic!("Holder should retain its tuple-valued field");
    };
    let payload = lir
        .term(payload.declared_type().term())
        .expect("the tuple-valued field type should resolve");
    let GenericLIRCompileTimeTermKind::TupleType { elements } = payload.kind() else {
        panic!("Holder.payload should retain its outer tuple structure");
    };
    let [direct_box, nested_tuple] = elements.as_slice() else {
        panic!("the outer tuple should retain both elements");
    };

    assert_specialization_of(&lir, *direct_box, struct_named(&lir, "Box"));
    let nested_tuple = lir
        .term(nested_tuple.term())
        .expect("the nested tuple should resolve");
    let GenericLIRCompileTimeTermKind::TupleType { elements } = nested_tuple.kind() else {
        panic!("the second outer element should remain a tuple");
    };
    let [unit, nested_box] = elements.as_slice() else {
        panic!("the nested tuple should retain Unit and Box");
    };
    assert_builtin(&lir, *unit, GenericLIRBuiltinType::Unit);
    assert_specialization_of(&lir, *nested_box, struct_named(&lir, "Box"));
}

#[test]
fn aggregate_operations_validate_against_their_exact_applied_template() {
    let lir = lower(
        "struct Pair<First, Second> {\n\
             var first: First\n\
             let second: Second\n\
         }\n\
         func update_and_project(value: Pair<Int32, Bool>) -> Int32 {\n\
             var local: Pair<Int32, Bool> = value\n\
             local.first = 4\n\
             return Pair<Int32, Bool>(first: local.first, second: false).first\n\
         }\n",
    );

    let pair = struct_named(&lir, "Pair");
    let function = lir
        .functions()
        .iter()
        .find(|function| {
            let declaration = lir
                .declaration(function.declaration())
                .expect("the function declaration should resolve");
            lir.binding(declaration.binding())
                .and_then(|binding| binding.name().text())
                == Some("update_and_project")
        })
        .expect("the aggregate-operation function should lower");
    let aggregate_operations = function
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter(|instruction| {
            matches!(
                instruction.kind(),
                lace_ir::GenericLIRInstructionKind::ConstructStruct { structure, .. }
                    if *structure == pair.id()
            ) || matches!(
                instruction.kind(),
                lace_ir::GenericLIRInstructionKind::ProjectField { field, .. }
                    if field.structure() == pair.id()
            ) || matches!(
                instruction.kind(),
                lace_ir::GenericLIRInstructionKind::UpdateField { field, .. }
                    if field.structure() == pair.id()
            )
        })
        .count();

    assert_eq!(
        aggregate_operations, 4,
        "construction, two projections, and functional update should all retain Pair's source identity",
    );
}

fn assert_specialization_of(
    program: &GenericLIRProgram,
    type_: lace_ir::GenericLIRType,
    expected: &lace_ir::GenericLIRStructDefinition,
) {
    let term = program
        .term(type_.term())
        .expect("an applied nominal type should resolve");
    let GenericLIRCompileTimeTermKind::Specialization { declaration, .. } = term.kind() else {
        panic!("an applied nominal child should remain a specialization term");
    };
    let inner = program
        .declaration(expected.declaration())
        .expect("the expected struct declaration should resolve");
    assert_eq!(
        inner.outer_content(),
        Some(declaration.declaration()),
        "the specialization should target the Generic layer enclosing the expected struct",
    );
}

fn assert_builtin(
    program: &GenericLIRProgram,
    type_: lace_ir::GenericLIRType,
    expected: GenericLIRBuiltinType,
) {
    let term = program
        .term(type_.term())
        .expect("a built-in type should resolve");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(actual))
            if *actual == expected
    ));
}

fn struct_named<'program>(
    program: &'program GenericLIRProgram,
    expected_name: &str,
) -> &'program lace_ir::GenericLIRStructDefinition {
    program
        .struct_definitions()
        .iter()
        .find(|definition| {
            let declaration = program
                .declaration(definition.declaration())
                .expect("a struct definition should retain its declaration");
            program
                .binding(declaration.binding())
                .and_then(|binding| binding.name().text())
                == Some(expected_name)
        })
        .unwrap_or_else(|| panic!("generic LIR should contain struct `{expected_name}`"))
}

fn lower(text: &str) -> GenericLIRProgram {
    lower_checked_program(&checked_program(text))
        .expect("the generic struct contract fixture should publish Generic LIR")
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect("a generic struct fixture should pass semantic analysis")
}
