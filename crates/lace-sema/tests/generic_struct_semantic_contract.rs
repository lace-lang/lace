//! Black-box contracts for generic nominal struct templates and applications.
//!
//! One source struct owns its field and synthesized-constructor identities.
//! Generic checking adds an ordered rigid telescope around that source
//! definition, while every admitted type-argument tuple selects one canonical
//! applied type and exact inner-Struct declaration environment. Source
//! annotations are checked once under rigid parameters; construction,
//! projection, and update derive specialized views without rechecking syntax or
//! manufacturing member identities per application. Value arguments and
//! concrete evidence for constrained applications remain later prototype
//! boundaries rather than surface claimed by this increment.
//!
//! These tests intentionally stop before runtime layout. A healthy generic
//! struct is checked semantic meaning even though Generic LIR cannot preserve
//! applied nominal arguments yet; that later boundary has its own contract in
//! `lace-ir`.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_diagnostics::Diagnostic;
use lace_sema::{
    check_module, CheckedProgram, DeclContentKind, HIRDeclaration, HIRExpression, HIRFunction,
    HIRStatement, NameLookup, SemanticError, SemanticFact, SemanticQuery,
    StructCopyableClosureMembership, StructID, StructRuntimeReadiness, TypeConvertibilityWitness,
    TypeData,
};

#[test]
fn one_rigid_template_owns_ordered_parameters_fields_and_constructor() {
    let checked = check(
        "struct Pair<First, Second: Type> {\n\
             let first: First\n\
             let second: Second\n\
         }\n",
    );
    let (generic, structure) = generic_struct_named(&checked, "Pair");
    let record = checked
        .semantic_database()
        .record(SemanticQuery::GenericSignature(generic))
        .expect("the generic struct should publish its rigid telescope");
    let SemanticFact::GenericSignature(generic_signature) = record.fact() else {
        panic!("Pair's outer declaration should retain a generic signature");
    };
    let signature = checked
        .struct_signature(structure)
        .expect("Pair should publish one rigid source signature");
    let TypeData::Struct(template_type) = checked
        .types()
        .data(signature.checked_type().type_id())
        .expect("the template result should have checked type data")
    else {
        panic!("Pair's template result should be a nominal struct application");
    };

    assert_eq!(generic_signature.parameters().len(), 2);
    assert_eq!(
        generic_signature.inner_declaration().content(),
        signature.declaration().content()
    );
    assert_ne!(
        generic_signature.inner_declaration().substitutions(),
        signature.declaration().substitutions(),
        "the template signature selects the rigid application frame",
    );
    assert_eq!(template_type.structure(), structure);
    assert_eq!(template_type.declaration(), signature.declaration());
    assert_eq!(signature.fields().len(), 2);
    for (field, parameter) in signature
        .fields()
        .iter()
        .zip(generic_signature.parameters())
    {
        assert_eq!(
            field.checked_type(),
            parameter
                .type_term()
                .expect("both Pair parameters are type-valued")
        );
    }
    assert_eq!(
        signature.constructor().result_type(),
        signature.checked_type()
    );
    assert_eq!(
        signature
            .constructor()
            .parameters()
            .iter()
            .map(|parameter| parameter.field())
            .collect::<Vec<_>>(),
        signature
            .fields()
            .iter()
            .map(|field| field.field())
            .collect::<Vec<_>>(),
    );
}

#[test]
fn struct_telescopes_expose_only_the_ordered_parameter_prefix() {
    let checked = check(
        "struct Ordered<Kind: Type, Value: Kind> {\n\
             let marker: Unit\n\
         }\n",
    );
    let (generic, _) = generic_struct_named(&checked, "Ordered");
    let record = checked
        .semantic_database()
        .record(SemanticQuery::GenericSignature(generic))
        .expect("the ordered struct telescope should be checked");
    let SemanticFact::GenericSignature(signature) = record.fact() else {
        panic!("Ordered should retain one generic signature");
    };

    assert_eq!(signature.parameters().len(), 2);
    assert_eq!(
        signature.parameters()[1].declared_type(),
        signature.parameters()[0]
            .type_term()
            .expect("the first parameter is type-valued"),
        "the second annotation resolves through the preceding telescope prefix",
    );
}

#[test]
fn poisoned_and_forward_referencing_telescopes_diagnose_without_panicking() {
    struct Case {
        source: &'static str,
        message: &'static str,
    }
    let cases = [
        Case {
            source: "struct Broken<Value: Missing> { let value: Value }\n",
            message: "unknown type `Missing`",
        },
        Case {
            source: "struct Forward<Value: Later, Later: Type> { let marker: Unit }\n",
            message:
                "generic parameter `Value` cannot refer to later parameter `Later` in its declared type",
        },
    ];

    for case in cases {
        let error = check_error(case.source);
        assert_eq!(only_diagnostic(&error).message(), case.message);
    }
}

#[test]
fn equal_applications_are_canonical_while_swapped_arguments_remain_distinct() {
    let checked = check(
        "struct Pair<First, Second> {\n\
             let first: First\n\
             let second: Second\n\
         }\n\
         func first() -> Pair<Int32, Bool> {\n\
             return Pair<Int32, Bool>(first: 1, second: true)\n\
         }\n\
         func repeated() -> Pair<Int32, Bool> {\n\
             return Pair<Int32, Bool>(first: 2, second: false)\n\
         }\n\
         func swapped() -> Pair<Bool, Int32> {\n\
             return Pair<Bool, Int32>(first: true, second: 3)\n\
         }\n",
    );
    let (_, source) = generic_struct_named(&checked, "Pair");
    let first = returned_construction(function_named(&checked, "first"));
    let repeated = returned_construction(function_named(&checked, "repeated"));
    let swapped = returned_construction(function_named(&checked, "swapped"));
    let TypeData::Struct(first_type) = checked
        .types()
        .data(first.checked_type().type_id())
        .expect("the first construction should have type data")
    else {
        panic!("the first construction should have applied nominal type");
    };
    let TypeData::Struct(swapped_type) = checked
        .types()
        .data(swapped.checked_type().type_id())
        .expect("the swapped construction should have type data")
    else {
        panic!("the swapped construction should have applied nominal type");
    };
    let TypeData::Struct(repeated_type) = checked
        .types()
        .data(repeated.checked_type().type_id())
        .expect("the repeated construction should have type data")
    else {
        panic!("the repeated construction should have applied nominal type");
    };

    assert_eq!(first.checked_type(), repeated.checked_type());
    assert_eq!(
        first.checked_type().as_compile_time_term(),
        repeated.checked_type().as_compile_time_term()
    );
    assert_ne!(first.checked_type(), swapped.checked_type());
    assert_eq!(first_type.structure(), source);
    assert_eq!(swapped_type.structure(), source);
    assert_eq!(first_type.declaration(), repeated_type.declaration());
    assert_ne!(first_type.declaration(), swapped_type.declaration());
    assert_eq!(first.constructor(), repeated.constructor());
    assert_eq!(first.constructor(), swapped.constructor());
    assert_eq!(
        first
            .initializers()
            .iter()
            .map(|initializer| initializer.field())
            .collect::<Vec<_>>(),
        swapped
            .initializers()
            .iter()
            .map(|initializer| initializer.field())
            .collect::<Vec<_>>(),
        "all applications reuse source-owned field identities",
    );
}

#[test]
fn specialized_projection_and_update_use_recursively_substituted_field_types() {
    let checked = check(
        "struct Pair<First, Second> {\n\
             var first: First\n\
             let second: Second\n\
         }\n\
         struct Box<Value> { let value: Value }\n\
         func project_pair(value: Box<Pair<Int32, Bool>>) -> Int32 {\n\
             return value.value.first\n\
         }\n\
         func project_tuple(value: Box<Tuple<Int32, Bool>>) -> Int32 {\n\
             return value.value.0\n\
         }\n\
         func update(value: Pair<Int32, Bool>) -> Int32 {\n\
             var local: Pair<Int32, Bool> = value\n\
             local.first = 4\n\
             return local.first\n\
         }\n",
    );

    for name in ["project_pair", "project_tuple", "update"] {
        let function = function_named(&checked, name);
        assert_eq!(
            function.return_type(),
            checked.types().int32(),
            "`{name}` should see fully substituted stored types",
        );
    }
}

#[test]
fn applied_struct_types_compose_through_generic_callable_specialization() {
    let checked = check(
        "struct Pair<First, Second> {\n\
             let first: First\n\
             let second: Second\n\
         }\n\
         func identity<Value>(value: Value) -> Value {\n\
             return value\n\
         }\n\
         func use(value: Pair<Int32, Bool>) -> Pair<Int32, Bool> {\n\
             return identity(value)\n\
         }\n",
    );

    assert_eq!(
        function_named(&checked, "use").return_type(),
        returned_expression(function_named(&checked, "use")).checked_type(),
        "specializing a generic callable must preserve the canonical applied nominal type",
    );
}

#[test]
fn constrained_generic_struct_template_checks_before_concrete_evidence_support() {
    let checked = check(
        "interface Printable {}\n\
         struct Box<Value: Printable> { let value: Value }\n",
    );
    let (_, structure) = generic_struct_named(&checked, "Box");

    assert!(
        checked.struct_signature(structure).is_some(),
        "the rigid template's own abstract evidence must remain a valid struct selection",
    );
}

#[test]
fn unused_recursive_templates_defer_closed_containment_to_instance_planning() {
    let checked = check(
        "struct Direct<Value> { let next: Direct<Value> }\n\
         struct Left<Value> { let right: Right<Value> }\n\
         struct Right<Value> { let left: Left<Value> }\n\
         struct Expanding<Value> { let next: Expanding<(Value, Value)> }\n",
    );

    for name in ["Direct", "Left", "Right", "Expanding"] {
        let (_, structure) = generic_struct_named(&checked, name);
        assert!(checked.struct_signature(structure).is_some());
        assert_eq!(
            checked.struct_runtime_readiness(structure),
            Some(&StructRuntimeReadiness::DeferredGeneric),
            "source containment must not diagnose `{name}` before a closed instance is reachable",
        );
        assert_eq!(
            checked.struct_copyable_closure_membership(structure),
            Some(&StructCopyableClosureMembership::DeferredGeneric),
            "source copyability must not classify `{name}` without closed arguments",
        );
    }
}

#[test]
fn generic_deferral_preserves_non_generic_closure_authority() {
    let checked = check(
        "struct Box<Value> { let value: Value }\n\
         struct Ready { let value: Int32 }\n\
         struct Holder { let box: Box<Int32> }\n",
    );
    let (_, generic) = generic_struct_named(&checked, "Box");
    let ready = direct_struct_named(&checked, "Ready");
    let holder = direct_struct_named(&checked, "Holder");

    assert_eq!(
        checked.struct_runtime_readiness(generic),
        Some(&StructRuntimeReadiness::DeferredGeneric)
    );
    assert_eq!(
        checked.struct_runtime_readiness(ready),
        Some(&StructRuntimeReadiness::Ready)
    );
    assert!(matches!(
        checked.struct_runtime_readiness(holder),
        Some(StructRuntimeReadiness::Unsupported(_))
    ));
    assert_eq!(
        checked.struct_copyable_closure_membership(ready),
        Some(&StructCopyableClosureMembership::Member)
    );
    assert!(matches!(
        checked.struct_copyable_closure_membership(holder),
        Some(StructCopyableClosureMembership::Outside(_))
    ));

    let error = check_error(
        "struct Box<Value> { let value: Value }\n\
         struct ConcreteCycle { let next: ConcreteCycle }\n",
    );
    assert_eq!(
        only_diagnostic(&error).message(),
        "recursive by-value struct containment",
        "deferring the generic node must not suppress concrete source cycles",
    );
}

#[test]
fn result_only_applied_struct_specialization_is_a_typed_capability_boundary() {
    let error = check_error(
        "struct Box<Value> { let value: Value }\n\
         func wrap<Value>(value: Value) -> Box<Value> {\n\
             return Box<Value>(value: value)\n\
         }\n\
         func use() -> Unit {\n\
             let box = wrap<Int32>(1)\n\
             return ()\n\
         }\n",
    );

    let diagnostic = only_diagnostic(&error);
    assert_eq!(diagnostic.message(), "could not specialize generic `wrap`",);
    assert_eq!(
        diagnostic.primary().message(),
        "specializing this callable would require a new applied nominal type before candidate selection",
        "materializing a new applied nominal result must diagnose rather than panic or depend on an unrelated annotation",
    );
}

#[test]
fn bare_wrong_arity_and_wrong_category_applications_are_focused() {
    struct Case {
        annotation: &'static str,
        message: &'static str,
    }
    let cases = [
        Case {
            annotation: "Pair",
            message: "generic struct `Pair` requires type arguments",
        },
        Case {
            annotation: "Pair<Int32>",
            message: "generic `Pair` expects 2 arguments, but 1 was provided",
        },
        Case {
            annotation: "Pair<4, Bool>",
            message: "expected a type, found an integer literal",
        },
    ];

    for case in cases {
        let source = format!(
            "struct Pair<First, Second> {{ let first: First\n let second: Second }}\n\
             func bad(value: {}) -> Unit {{ return () }}\n",
            case.annotation,
        );
        let error = check_error(&source);
        let diagnostic = only_diagnostic(&error);
        assert_eq!(diagnostic.message(), case.message);
    }
}

fn check(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect("the generic struct contract fixture should check")
}

fn check_error(text: &str) -> SemanticError {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid generic struct fixture should be diagnosed")
}

fn only_diagnostic(error: &SemanticError) -> &Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "one generic struct defect should produce one focused diagnostic: {:#?}",
            error.diagnostics()
        );
    };
    diagnostic
}

fn generic_struct_named(program: &CheckedProgram, name: &str) -> (lace_sema::DeclRef, StructID) {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("the fixture should contain one declaration named `{name}`");
    };
    let generic = candidate.declaration();
    let DeclContentKind::Generic(generic_content) = program
        .declarations()
        .content(generic.content())
        .expect("the generic struct binding should resolve")
        .kind()
    else {
        panic!("`{name}` should expose generic content");
    };
    let DeclContentKind::Struct(structure) = program
        .declarations()
        .content(generic_content.inner_content())
        .expect("the generic wrapper's inner content should resolve")
        .kind()
    else {
        panic!("`{name}` should wrap nominal struct content");
    };
    (generic, structure.struct_id())
}

fn direct_struct_named(program: &CheckedProgram, name: &str) -> StructID {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("the fixture should contain one declaration named `{name}`");
    };
    let DeclContentKind::Struct(structure) = program
        .declarations()
        .content(candidate.declaration().content())
        .expect("the direct struct binding should resolve")
        .kind()
    else {
        panic!("`{name}` should expose direct nominal struct content");
    };
    structure.struct_id()
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == expected_name => {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn returned_construction(function: &HIRFunction) -> &lace_sema::HIRStructConstructionExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    let HIRExpression::StructConstruction(construction) =
        strip_identity_coercions(statement.expression())
    else {
        panic!("the fixture function should return a struct construction");
    };
    construction
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    strip_identity_coercions(statement.expression())
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        assert!(matches!(
            coercion.witness(),
            TypeConvertibilityWitness::Identity(_)
        ));
        expression = coercion.operand();
    }
    expression
}
