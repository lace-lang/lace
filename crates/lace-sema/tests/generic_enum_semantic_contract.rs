//! Black-box contracts for generic nominal enum templates and applications.
//!
//! One source declaration owns the enum, case, and payload-slot inventories.
//! Its generic telescope is checked once under rigid parameters. Every explicit
//! closed application then selects one canonical declaration environment and
//! derives a substituted payload view without manufacturing application-local
//! case identities or rechecking source syntax.
//!
//! This contract stops at semantic construction. Generic enum matching,
//! inhabitation, Generic LIR publication, representation planning, and Core
//! `Result` belong to later compiler checkpoints.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_diagnostics::Diagnostic;
use lace_sema::{
    check_module, CheckedProgram, CompileTimeNormalForm, DeclContentKind, HIRDeclaration,
    HIREnumCaseConstructionExpression, HIRExpression, HIRFunction, HIRStatement, NameLookup,
    SemanticError, SemanticFact, SemanticQuery, TypeConvertibilityWitness, TypeData,
};

#[test]
fn one_rigid_template_owns_the_complete_case_and_payload_inventory() {
    let checked = check(
        "enum Result<Value, Error: Type> {\n\
             case Success(Value)\n\
             case Failure(error: Error)\n\
         }\n",
    );
    let (generic, enumeration) = generic_enum_named(&checked, "Result");
    let record = checked
        .semantic_database()
        .record(SemanticQuery::GenericSignature(generic))
        .expect("the generic enum should publish its rigid telescope");
    let SemanticFact::GenericSignature(generic_signature) = record.fact() else {
        panic!("Result's outer declaration should retain a generic signature");
    };
    let signature = checked
        .enum_signature(enumeration)
        .expect("Result should publish one rigid source signature");
    let TypeData::Enum(template_type) = checked
        .types()
        .data(signature.checked_type().type_id())
        .expect("the template result should have checked type data")
    else {
        panic!("Result's template result should be a nominal enum application");
    };
    let definition = checked
        .enums()
        .definition(enumeration)
        .expect("Result should retain one complete source definition");
    let [success, failure] = definition.cases() else {
        panic!("Result should retain its two source cases");
    };
    let [success_signature, failure_signature] = signature.cases() else {
        panic!("Result should retain two checked case signatures");
    };

    assert_eq!(generic_signature.parameters().len(), 2);
    assert_eq!(
        generic_signature.inner_declaration().content(),
        signature.declaration().content(),
    );
    assert_ne!(
        generic_signature.inner_declaration().substitutions(),
        signature.declaration().substitutions(),
        "the template signature selects the rigid application frame",
    );
    assert_eq!(template_type.enum_id(), enumeration);
    assert_eq!(template_type.declaration(), signature.declaration());
    assert_eq!(success_signature.case(), success.id());
    assert_eq!(failure_signature.case(), failure.id());
    assert_eq!(
        success_signature.payload()[0].checked_type(),
        generic_signature.parameters()[0]
            .type_term()
            .expect("Value should be type-valued"),
    );
    assert_eq!(
        failure_signature.payload()[0].checked_type(),
        generic_signature.parameters()[1]
            .type_term()
            .expect("Error should be type-valued"),
    );
}

#[test]
fn enum_telescopes_preserve_prefix_visibility_and_independent_failures() {
    let checked = check(
        "enum Ordered<Kind: Type, Value: Kind> {\n\
             case Marker\n\
         }\n",
    );
    let (generic, _) = generic_enum_named(&checked, "Ordered");
    let record = checked
        .semantic_database()
        .record(SemanticQuery::GenericSignature(generic))
        .expect("the ordered enum telescope should be checked");
    let SemanticFact::GenericSignature(signature) = record.fact() else {
        panic!("Ordered should retain one generic signature");
    };
    assert_eq!(
        signature.parameters()[1].declared_type(),
        signature.parameters()[0]
            .type_term()
            .expect("the first parameter is type-valued"),
    );

    for (source, message) in [
        (
            "enum Broken<Value: Missing> { case Value(Value) }\n",
            "unknown type `Missing`",
        ),
        (
            "enum Forward<Value: Later, Later: Type> { case Marker }\n",
            "generic parameter `Value` cannot refer to later parameter `Later` in its declared type",
        ),
    ] {
        assert_eq!(only_diagnostic(&check_error(source)).message(), message);
    }
}

#[test]
fn explicit_applications_are_canonical_and_reuse_source_case_slot_identities() {
    let checked = check(
        "enum Result<Value, Error> {\n\
             case Success(Value)\n\
             case Failure(error: Error)\n\
         }\n\
         func first() -> Result<Int32, Bool> {\n\
             return Result<Int32, Bool>.Success(1)\n\
         }\n\
         func repeated() -> Result<Int32, Bool> {\n\
             return Result<Int32, Bool>.Failure(error: false)\n\
         }\n\
         func swapped() -> Result<Bool, Int32> {\n\
             return Result<Bool, Int32>.Success(true)\n\
         }\n",
    );
    let (_, enumeration) = generic_enum_named(&checked, "Result");
    let definition = checked
        .enums()
        .definition(enumeration)
        .expect("Result should retain its source definition");
    let first = returned_construction(function_named(&checked, "first"));
    let repeated = returned_construction(function_named(&checked, "repeated"));
    let swapped = returned_construction(function_named(&checked, "swapped"));
    let TypeData::Enum(first_type) = checked
        .types()
        .data(first.checked_type().type_id())
        .expect("the first application should have enum type data")
    else {
        panic!("the first construction should have an applied enum type");
    };
    let TypeData::Enum(repeated_type) = checked
        .types()
        .data(repeated.checked_type().type_id())
        .expect("the repeated application should have enum type data")
    else {
        panic!("the repeated construction should have an applied enum type");
    };
    let TypeData::Enum(swapped_type) = checked
        .types()
        .data(swapped.checked_type().type_id())
        .expect("the swapped application should have enum type data")
    else {
        panic!("the swapped construction should have an applied enum type");
    };

    assert_eq!(first.checked_type(), repeated.checked_type());
    assert_ne!(first.checked_type(), swapped.checked_type());
    assert_eq!(first_type.enum_id(), enumeration);
    assert_eq!(repeated_type.enum_id(), enumeration);
    assert_eq!(swapped_type.enum_id(), enumeration);
    assert_eq!(first_type.declaration(), repeated_type.declaration());
    assert_ne!(first_type.declaration(), swapped_type.declaration());
    let first_environment = checked
        .declarations()
        .substitution_environment(first_type.declaration().substitutions())
        .expect("the first application should retain its exact canonical environment");
    let first_arguments = first_environment.arguments();
    let [CompileTimeNormalForm::Concrete(first_value_argument), CompileTimeNormalForm::Concrete(first_error_argument)] =
        first_arguments
    else {
        panic!("Result<Int32, Bool> should retain its two concrete type arguments");
    };
    assert_eq!(
        first_value_argument.as_type_value(),
        Some(checked.types().int32().type_id()),
    );
    assert_eq!(
        first_error_argument.as_type_value(),
        Some(checked.types().bool_type().type_id()),
    );
    assert_eq!(first.case(), definition.cases()[0].id());
    assert_eq!(repeated.case(), definition.cases()[1].id());
    assert_eq!(swapped.case(), definition.cases()[0].id());
    assert_eq!(
        first.initializers()[0].slot(),
        swapped.initializers()[0].slot(),
        "applications reuse the exact source payload slot",
    );
    assert_eq!(
        first.initializers()[0].value().checked_type(),
        checked.types().int32(),
    );
    assert_eq!(
        repeated.initializers()[0].value().checked_type(),
        checked.types().bool_type(),
    );
    assert_eq!(
        swapped.initializers()[0].value().checked_type(),
        checked.types().bool_type(),
    );
    assert_eq!(
        checked.types().display(first.checked_type()).to_string(),
        "Result<Int32, Bool>",
    );
    assert_eq!(
        checked.types().display(swapped.checked_type()).to_string(),
        "Result<Bool, Int32>",
    );
    assert_eq!(
        checked.enum_case_may_be_inhabited(first.case()),
        None,
        "source case identity alone cannot select an applied inhabitation fact",
    );
    assert!(
        !checked.type_is_statically_uninhabited(first.checked_type()),
        "applied generic-enum inhabitation remains a conservative later checkpoint",
    );
}

#[test]
fn generic_callable_specialization_materializes_applied_enum_results() {
    let checked = check(
        "enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
         func wrap<Value>(value: Value) -> Result<Value, Bool> {\n\
             return Result<Value, Bool>.Success(value)\n\
         }\n\
         func use() -> Result<Int32, Bool> { return wrap<Int32>(7) }\n",
    );
    let use_function = function_named(&checked, "use");

    assert_eq!(
        checked
            .types()
            .display(use_function.return_type())
            .to_string(),
        "Result<Int32, Bool>",
    );
    assert_eq!(
        use_function.return_type(),
        strip_identity_coercions(returned_expression(use_function)).checked_type(),
        "the selected callable result and the explicit annotation share one application",
    );
}

#[test]
fn nested_payload_types_are_substituted_from_the_selected_application() {
    let checked = check(
        "struct Box<Value> { let value: Value }\n\
         enum Optional<Value> { case Some(Value); case None }\n\
         enum Nested<Value, Error> {\n\
             case Value(Box<Value>)\n\
             case Error((Error, Value))\n\
             case Optional(Optional<Value>)\n\
         }\n\
         func value(box: Box<Int32>) -> Nested<Int32, Bool> {\n\
             return Nested<Int32, Bool>.Value(box)\n\
         }\n\
         func error() -> Nested<Int32, Bool> {\n\
             return Nested<Int32, Bool>.Error((false, 4))\n\
         }\n\
         func optional() -> Nested<Int32, Bool> {\n\
             return Nested<Int32, Bool>.Optional(Optional<Int32>.Some(4))\n\
         }\n",
    );
    let value = returned_construction(function_named(&checked, "value"));
    let error = returned_construction(function_named(&checked, "error"));
    let optional = returned_construction(function_named(&checked, "optional"));

    assert_eq!(
        checked
            .types()
            .display(value.initializers()[0].value().checked_type())
            .to_string(),
        "Box<Int32>",
    );
    assert_eq!(
        checked
            .types()
            .display(error.initializers()[0].value().checked_type())
            .to_string(),
        "Tuple<Bool, Int32>",
    );
    assert_eq!(
        checked
            .types()
            .display(optional.initializers()[0].value().checked_type())
            .to_string(),
        "Optional<Int32>",
    );
}

#[test]
fn a_recursive_payload_reuses_the_rigid_template_under_its_own_application() {
    let checked = check(
        "enum List<Value> { case Cons(Value, List<Value>); case Nil }\n\
         func singleton() -> List<Int32> {\n\
             return List<Int32>.Cons(1, List<Int32>.Nil())\n\
         }\n",
    );
    let singleton = returned_construction(function_named(&checked, "singleton"));

    assert_eq!(
        checked
            .types()
            .display(singleton.initializers()[1].value().checked_type())
            .to_string(),
        "List<Int32>",
    );
    assert_eq!(
        singleton.initializers()[1].value().checked_type(),
        singleton.checked_type(),
        "the recursive payload application shares its owning result type",
    );
}

#[test]
fn applied_enums_do_not_supply_uninhabited_control_flow_evidence_yet() {
    let error = check_error(
        "enum Empty<Value> {}\n\
         func invalid(value: Empty<Int32>) -> Unit {\n\
             value\n\
         }\n",
    );

    assert_eq!(
        only_diagnostic(&error).message(),
        "expression statement must have type `Unit`",
    );
}

#[test]
fn construction_requires_an_explicit_complete_generic_owner() {
    struct Case {
        source: &'static str,
        message: &'static str,
    }
    let cases = [
        Case {
            source: "enum Result<Value, Error> { case Success(Value) }\n\
                     func bad() -> Result<Int32, Bool> { return Result.Success(1) }\n",
            message: "generic enum `Result` requires type arguments for case construction",
        },
        Case {
            source: "enum Result<Value, Error> { case Success(Value) }\n\
                     func bad(value: Result) -> Unit { return () }\n",
            message: "generic enum `Result` requires type arguments",
        },
        Case {
            source: "enum Result<Value, Error> { case Success(Value) }\n\
                     func bad() -> Result<Int32, Bool> { return Result<Int32>.Success(1) }\n",
            message: "generic `Result` expects 2 arguments, but 1 was provided",
        },
        Case {
            source: "enum Result<Value, Error> { case Success(Value) }\n\
                     func bad() -> Result<Int32, Bool> { return Result<4, Bool>.Success(1) }\n",
            message: "expected a type, found an integer literal",
        },
    ];

    for case in cases {
        let error = check_error(case.source);
        assert_eq!(only_diagnostic(&error).message(), case.message);
    }
}

#[test]
fn applied_cases_retain_strict_case_and_payload_diagnostics() {
    struct Case {
        expression: &'static str,
        message: &'static str,
    }
    let cases = [
        Case {
            expression: "Result<Int32, Bool>.Missing(1)",
            message: "enum `Result` has no visible case named `Missing`",
        },
        Case {
            expression: "Result<Int32, Bool>.Success()",
            message: "enum case `Result.Success` expects 1 argument, but 0 were provided",
        },
        Case {
            expression: "Result<Int32, Bool>.Failure(false)",
            message: "missing argument label `error`",
        },
        Case {
            expression: "Result<Int32, Bool>.Success(true)",
            message: "expected `Int32`, found `Bool`",
        },
    ];

    for case in cases {
        let error = check_error(&format!(
            "enum Result<Value, Error> {{\n\
                 case Success(Value)\n\
                 case Failure(error: Error)\n\
             }}\n\
             func bad() -> Result<Int32, Bool> {{ return {} }}\n",
            case.expression,
        ));
        assert_eq!(only_diagnostic(&error).message(), case.message);
    }
}

#[test]
fn matching_an_applied_enum_remains_a_focused_later_checkpoint() {
    let error = check_error(
        "enum Optional<Value> { case Some(Value); case None }\n\
         func bad(value: Optional<Int32>) -> Int32 {\n\
             match value { case .Some(let item): return item; case .None: return 0 }\n\
         }\n",
    );

    assert_eq!(
        only_diagnostic(&error).message(),
        "matching applied generic enums is not implemented yet",
    );
}

fn check(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect("the generic enum contract fixture should check")
}

fn check_error(text: &str) -> SemanticError {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid generic enum fixture should be diagnosed")
}

fn only_diagnostic(error: &SemanticError) -> &Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "one generic enum defect should produce one focused diagnostic: {:#?}",
            error.diagnostics(),
        );
    };
    diagnostic
}

fn generic_enum_named(
    program: &CheckedProgram,
    name: &str,
) -> (lace_sema::DeclRef, lace_sema::EnumID) {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("the fixture should contain one declaration named `{name}`");
    };
    let generic = candidate.declaration();
    let DeclContentKind::Generic(generic_content) = program
        .declarations()
        .content(generic.content())
        .expect("the generic enum binding should resolve")
        .kind()
    else {
        panic!("`{name}` should expose generic content");
    };
    let DeclContentKind::Enum(enumeration) = program
        .declarations()
        .content(generic_content.inner_content())
        .expect("the generic wrapper's inner content should resolve")
        .kind()
    else {
        panic!("`{name}` should wrap nominal enum content");
    };
    (generic, enumeration.enum_id())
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

fn returned_construction(function: &HIRFunction) -> &HIREnumCaseConstructionExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    let HIRExpression::EnumCaseConstruction(construction) =
        strip_identity_coercions(statement.expression())
    else {
        panic!("the fixture function should return an enum construction");
    };
    construction
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    statement.expression()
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
