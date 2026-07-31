//! Black-box semantic contracts for the source-backed `C.equal` target operation.
//!
//! `C.equal` behaves like an ordinary safe callable after semantic checking,
//! but neither matching source text nor an ordinary function declaration may
//! acquire its compiler-known meaning. Authentication must combine the exact C
//! component, the `c_equal` role, its canonical signature, and a program-owned
//! declaration identity before publishing any target facility.
//!
//! These tests examine the dedicated registry and HIR inventory, then exercise
//! the ordinary qualified-call pipeline. Negative fixtures keep structural,
//! type, label, effect, and authority failures at their owning boundary so an
//! invalid compiler component never leaks a partially usable C environment.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_module, check_semantic_program, dump_hir_module, CallableEffects, CallableSignature,
    CheckedProgram, CompilerOperation, DeclContentKind, DeclOrigin, EnvironmentModuleRole,
    EnvironmentModuleSyntaxInput, HIRCallAuthorization, HIRCallExpression, HIRCallSite,
    HIRDeclaration, HIRExpression, HIRFunction, HIRStatement, IndexedSyntaxKind, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    SemanticFact, SemanticProgramCheckError, SemanticProgramInput, SemanticQuery, TargetCarrier,
    TargetOperation,
};
use lace_source::SourceManager;

const C_TYPES: &str = "target(c_int) type Int;\n\
                       target(c_size) type Size;\n\
                       target(c_raw_pointer) type RawPtr;\n\
                       target(c_pointer) type Ptr<Element: Type>;\n";
const C_EQUAL: &str = "target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
const POSIX_SOURCE: &str = "target(posix_ssize) type SSize;\n";

// ## Authenticated Identity and Presentation
//
// The registry is lowering authority; the declaration index is ordinary name
// and callable identity; and the HIR module is source-facing presentation.
// All three views must retain the same sealed operation ID and canonical
// signature without placing the operation among executable function bodies.

#[test]
fn complete_c_component_publishes_exact_c_equal_identity_signature_and_hir() {
    let checked = check_c_program(&format!("{C_TYPES}{C_EQUAL}"), "import C\n");
    let operation = checked
        .target_facilities()
        .operation(TargetOperation::CEqual)
        .expect("the complete C component should authenticate C.equal");
    let operation_id = operation.id();
    let c_module = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("C should be active");
    let c_int = carrier_type(&checked, TargetCarrier::CInt);

    assert_eq!(TargetOperation::ALL, [TargetOperation::CEqual]);
    assert_eq!(
        operation_id.operation(),
        CompilerOperation::Target(TargetOperation::CEqual)
    );
    assert_eq!(operation_id.declaration(), operation.declaration());
    assert_eq!(operation_id.qualified_name(), "C.equal");
    assert_eq!(TargetOperation::CEqual.role_name(), "c_equal");
    assert_eq!(TargetOperation::CEqual.declaration_name(), "equal");
    assert_eq!(
        TargetOperation::CEqual.environment_module_role(),
        EnvironmentModuleRole::C,
    );
    assert_eq!(operation.module(), c_module.id());
    assert_eq!(operation.name_span().len(), "equal".len());

    let registered = checked.target_facilities().operations().collect::<Vec<_>>();
    let [registered] = registered.as_slice() else {
        panic!("the initial target-operation registry should contain only C.equal");
    };
    assert_eq!(registered.id(), operation_id);

    let content = checked
        .declarations()
        .content(operation.declaration().content())
        .expect("the operation declaration should resolve");
    let DeclContentKind::CompilerOperation(declaration) = content.kind() else {
        panic!("C.equal must not impersonate a function, intrinsic, or foreign declaration");
    };
    assert_eq!(declaration.operation(), operation_id);
    assert_eq!(declaration.signature(), operation.signature());
    assert_eq!(
        callable_signature(&checked, operation.declaration()),
        operation.signature(),
    );

    let binding = checked
        .declarations()
        .binding(content.binding())
        .expect("the operation should retain its authenticated binding");
    assert_eq!(binding.module(), c_module.id());
    let DeclOrigin::TargetFacility(syntax) = binding.origin() else {
        panic!("the operation should retain target-facility source provenance");
    };
    assert_eq!(
        checked
            .declarations()
            .syntax(syntax)
            .expect("the target-operation syntax identity should resolve")
            .kind(),
        IndexedSyntaxKind::CompilerOperationDeclaration,
    );

    let c_hir = c_module
        .hir()
        .expect("the authenticated C module should retain HIR presentation");
    let [hir_operation] = c_hir.compiler_operations() else {
        panic!("C HIR should contain one kind-local target operation");
    };
    assert_eq!(hir_operation.operation(), operation_id);
    assert_eq!(hir_operation.signature(), operation.signature());
    assert_eq!(hir_operation.name_span(), operation.name_span());
    assert_eq!(hir_operation.signature_span(), operation.signature_span());
    assert_eq!(
        hir_operation.declaration_span(),
        operation.declaration_span(),
    );
    assert!(
        c_hir.declarations().is_empty(),
        "a target operation is metadata, not an executable function body",
    );

    let [left, right] = operation.signature().parameters() else {
        panic!("C.equal should have exactly two canonical parameters");
    };
    assert_eq!(left.external_label(), Some("left"));
    assert_eq!(right.external_label(), Some("right"));
    assert_eq!(left.checked_type(), c_int);
    assert_eq!(right.checked_type(), c_int);
    assert_eq!(
        operation.signature().return_type(),
        checked.types().bool_type()
    );
    assert_eq!(operation.signature().effects(), CallableEffects::SAFE);
    let hir_dump = dump_hir_module(&checked, c_hir);
    assert!(
        hir_dump.contains("compiler operation C.equal(left: C.Int, right: C.Int) -> Bool"),
        "the public HIR dump should expose target-operation identity and signature:\n{hir_dump}",
    );
}

#[test]
fn aliases_and_internal_parameter_names_do_not_change_the_authenticated_contract() {
    let c_source = format!(
        "{C_TYPES}\
         alias IntegerCarrier = Int\n\
         alias TruthValue = Bool\n\
         target(c_equal) func equal(left first: IntegerCarrier, right second: IntegerCarrier) -> TruthValue;\n"
    );
    let checked = check_c_program(&c_source, "import C\n");
    let operation = checked
        .target_facilities()
        .operation(TargetOperation::CEqual)
        .expect("transparent aliases should normalize to the exact operation contract");
    let [left, right] = operation.signature().parameters() else {
        panic!("C.equal should retain two parameters after alias normalization");
    };

    assert_eq!(left.external_label(), Some("left"));
    assert_eq!(right.external_label(), Some("right"));
    assert_eq!(
        left.checked_type(),
        carrier_type(&checked, TargetCarrier::CInt),
    );
    assert_eq!(right.checked_type(), left.checked_type());
    assert_eq!(
        operation.signature().return_type(),
        checked.types().bool_type()
    );
}

#[test]
fn compiler_operations_share_ordinary_overload_selection_without_magic_preference() {
    let c_source = format!(
        "{C_TYPES}{C_EQUAL}\
         func equal(value: Bool) -> Bool {{ return value }}\n"
    );
    let primary = "import C\n\
                   func target_choice() -> Bool {\n\
                       return C.equal(left: 0, right: 0)\n\
                   }\n\
                   func ordinary_choice() -> Bool {\n\
                       return C.equal(true)\n\
                   }\n";
    let checked = check_c_program(&c_source, primary);
    let operation = checked
        .target_facilities()
        .operation(TargetOperation::CEqual)
        .expect("the exact operation should authenticate beside an ordinary overload");
    let target_call = returned_call(function_named(&checked, "target_choice"));
    let ordinary_call = returned_call(function_named(&checked, "ordinary_choice"));

    assert_eq!(target_call.callee(), operation.declaration());
    assert_ne!(ordinary_call.callee(), operation.declaration());
    assert_eq!(target_call.callee_name(), "C.equal");
    assert_eq!(ordinary_call.callee_name(), "C.equal");
}

// ## Ordinary Calls with Sealed Meaning
//
// Qualified lookup chooses the operation's declaration and then delegates to
// the normal label, effect, and contextual-expression machinery. HIR records
// that exact callee, while same-named ordinary source remains a distinct
// callable and cannot acquire the operation role by resemblance.

#[test]
fn qualified_calls_retain_operation_identity_labels_safe_authorization_and_c_int_literals() {
    let primary = "import C\n\
                   func equal(left lhs: C.Int, right rhs: C.Int) -> Bool { return false }\n\
                   func target(value: C.Int) -> Bool {\n\
                       return C.equal(left: value, right: 0)\n\
                   }\n\
                   func literal_pair() -> Bool {\n\
                       return C.equal(left: 0x2A, right: 42)\n\
                   }\n\
                   func ordinary(value: C.Int) -> Bool {\n\
                       return equal(left: value, right: 0)\n\
                   }\n";
    let checked = check_c_program(&format!("{C_TYPES}{C_EQUAL}"), primary);
    let operation = checked
        .target_facilities()
        .operation(TargetOperation::CEqual)
        .expect("C.equal should authenticate");
    let c_int = carrier_type(&checked, TargetCarrier::CInt);

    let target_call = returned_call(function_named(&checked, "target"));
    assert_eq!(target_call.callee(), operation.declaration());
    assert_eq!(target_call.callee_name(), "C.equal");
    assert_eq!(target_call.authorization(), HIRCallAuthorization::Unmarked);
    assert_eq!(target_call.checked_type(), checked.types().bool_type());
    assert!(target_call.evidence_arguments().is_empty());
    let HIRCallSite::Named { spelling, .. } = target_call.call_site() else {
        panic!("C.equal should remain an ordinary named direct call in HIR");
    };
    assert_eq!(spelling, "C.equal");
    assert!(target_call.call_site().operator_declaration().is_none());

    let [value, zero] = target_call.arguments() else {
        panic!("C.equal should receive two operands in parameter order");
    };
    assert_eq!(
        identity_coercion_operand(value.value()).checked_type(),
        c_int
    );
    let HIRExpression::IntegerLiteral(zero) = zero.value() else {
        panic!("the right sentinel should materialize directly as C.Int");
    };
    assert_eq!(zero.text(), "0");
    assert_eq!(zero.value(), 0);
    assert_eq!(zero.checked_type(), c_int);

    let pair_call = returned_call(function_named(&checked, "literal_pair"));
    for (argument, (expected_text, expected_value)) in
        pair_call.arguments().iter().zip([("0x2A", 42), ("42", 42)])
    {
        let HIRExpression::IntegerLiteral(literal) = argument.value() else {
            panic!("both C.equal literal operands should materialize directly as C.Int");
        };
        assert_eq!(literal.text(), expected_text);
        assert_eq!(literal.value(), expected_value);
        assert_eq!(literal.checked_type(), c_int);
    }

    let ordinary_call = returned_call(function_named(&checked, "ordinary"));
    let ordinary_function = function_named(&checked, "equal");
    assert_eq!(ordinary_call.callee(), ordinary_function.declaration());
    assert_ne!(ordinary_call.callee(), operation.declaration());
}

#[test]
fn call_labels_are_checked_before_target_literal_materialization() {
    let oversized = "340282366920938463463374607431768211456";
    let cases = [
        (
            format!("C.equal({oversized}, right: 0)"),
            "missing argument label `left`",
        ),
        (
            format!("C.equal(right: 0, left: {oversized})"),
            "argument labels are out of declaration order",
        ),
        (
            format!("C.equal(other: {oversized}, right: 0)"),
            "unexpected argument label `other`",
        ),
        (
            format!("C.equal(left: 0, left: {oversized})"),
            "duplicate written label `left`",
        ),
    ];

    for (call, expected_message) in cases {
        let primary = format!("import C\nfunc invalid() -> Bool {{ return {call} }}\n");
        let error = semantic_error(
            check_c_program_result(&format!("{C_TYPES}{C_EQUAL}"), &primary)
                .expect_err("an invalid label vector must reject the operation call"),
        );
        let [diagnostic] = error.diagnostics() else {
            panic!("label matching should fail once before inspecting target literal bounds");
        };
        assert_eq!(diagnostic.message(), expected_message);
        assert!(!diagnostic.message().contains("range"));
    }
}

#[test]
fn c_equal_is_safe_but_its_selected_arguments_still_obey_c_int_bounds() {
    let redundant = "import C\n\
                     func invalid() -> Bool {\n\
                         return unsafe C.equal(left: 0, right: 0)\n\
                     }\n";
    let redundant_error = semantic_error(
        check_c_program_result(&format!("{C_TYPES}{C_EQUAL}"), redundant)
            .expect_err("an explicit unsafe marker on C.equal is redundant"),
    );
    let [diagnostic] = redundant_error.diagnostics() else {
        panic!("the redundant marker should produce one focused diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "redundant `unsafe` marker on call to `C.equal`",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this marker does not authorize an unsafe operation",
    );

    let out_of_range = "import C\n\
                        func invalid() -> Bool {\n\
                            return C.equal(left: 2147483648, right: 0)\n\
                        }\n";
    let range_error = semantic_error(
        check_c_program_result(&format!("{C_TYPES}{C_EQUAL}"), out_of_range)
            .expect_err("a selected C.equal operand must fit C.Int"),
    );
    let [diagnostic] = range_error.diagnostics() else {
        panic!("one selected out-of-range operand should produce one diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "integer literal is outside the `C.Int` range",
    );
}

// ## Authentication Failures
//
// Structural validation owns role, declaration kind, name, arity, and external
// labels before any declaration is bound. Canonical type checking follows only
// for a structurally exact claim. Each malformed inventory rejects the entire
// semantic product with one source-local diagnostic.

#[test]
fn c_equal_role_requires_one_exact_c_owned_function_shape() {
    let c_cases = [
        (
            C_TYPES.to_owned(),
            "compiler C component is missing target-operation role `c_equal`",
        ),
        (
            format!("{C_TYPES}{C_EQUAL}{C_EQUAL}"),
            "duplicate target-operation role `c_equal`",
        ),
        (
            format!("{C_TYPES}target(c_equal) type Equal;\n"),
            "target-operation role `c_equal` requires a function declaration",
        ),
        (
            format!("{C_TYPES}target(c_equal) func same(left lhs: Int, right rhs: Int) -> Bool;\n"),
            "target-operation role `c_equal` must declare `equal`",
        ),
        (
            format!("{C_TYPES}target(c_equal) func equal(left lhs: Int) -> Bool;\n"),
            "target operation `C.equal` requires exactly two parameters",
        ),
        (
            format!("{C_TYPES}target(c_equal) func equal(lhs: Int, right rhs: Int) -> Bool;\n"),
            "target operation `C.equal` requires external label `left`",
        ),
        (
            format!(
                "{C_TYPES}target(c_equal) func equal(left lhs: Int, value rhs: Int) -> Bool;\n"
            ),
            "target operation `C.equal` requires external label `right`",
        ),
        (
            format!(
                "{C_TYPES}target(c_equal) func equal(right rhs: Int, left lhs: Int) -> Bool;\n"
            ),
            "target operation `C.equal` requires external label `left`",
        ),
        (
            format!("{C_TYPES}target(c_equal) func equal(left lhs: Int, left rhs: Int) -> Bool;\n"),
            "target operation `C.equal` requires external label `right`",
        ),
    ];

    for (c_source, expected_message) in c_cases {
        let error = semantic_error(
            check_c_program_result(&c_source, "")
                .expect_err("a malformed C.equal claim must reject the complete C component"),
        );
        let [diagnostic] = error.diagnostics() else {
            panic!("one malformed operation shape should produce one focused diagnostic");
        };
        assert_eq!(diagnostic.message(), expected_message);
    }

    let posix_source = format!("{POSIX_SOURCE}{C_EQUAL}");
    let error = semantic_error(
        check_posix_program_result(&posix_source, "")
            .expect_err("the C operation role cannot authenticate in POSIX"),
    );
    let [diagnostic] = error.diagnostics() else {
        panic!("the wrong environment role should produce one diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "target-operation role `c_equal` belongs to the C environment module",
    );
}

#[test]
fn c_equal_parameter_and_result_types_require_exact_authenticated_identities() {
    let cases = [
        (
            format!(
                "{C_TYPES}target(c_equal) func equal(left lhs: Size, right rhs: Int) -> Bool;\n"
            ),
            "target operation `C.equal` parameters must have type `C.Int`",
        ),
        (
            format!(
                "{C_TYPES}target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Int32;\n"
            ),
            "target operation `C.equal` must return kernel `Bool`",
        ),
    ];

    for (c_source, expected_message) in cases {
        let error = semantic_error(
            check_c_program_result(&c_source, "import C\nalias Visible = C.Int\n")
                .expect_err("a lookalike operation signature must reject the whole transaction"),
        );
        let [diagnostic] = error.diagnostics() else {
            panic!("signature authentication should fail without a use-site cascade");
        };
        assert_eq!(diagnostic.message(), expected_message);
    }
}

#[test]
fn copied_claims_and_same_named_functions_cannot_forge_c_equal_authority() {
    let copied = C_EQUAL;
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let ordinary = parse_plain_module(&mut sources, "<lace-c>", copied)
        .expect("a copied operation claim should parse structurally");
    let error = check_module(KernelSyntaxInput::new(kernel.module()), ordinary.module())
        .expect_err("an ordinary virtual-looking source cannot authenticate C.equal");
    let [diagnostic] = error.diagnostics() else {
        panic!("the copied claim should produce one authority diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "`target` declarations require authenticated target-facility input",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this source domain cannot grant target-facility authority",
    );

    let ordinary_function = format!(
        "{C_TYPES}\
         func equal(left lhs: Int, right rhs: Int) -> Bool {{ return true }}\n"
    );
    let failure = semantic_error(
        check_c_program_result(&ordinary_function, "")
            .expect_err("a same-shaped ordinary C function cannot satisfy the target role"),
    );
    let [diagnostic] = failure.diagnostics() else {
        panic!("the missing operation role should remain the only diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "compiler C component is missing target-operation role `c_equal`",
    );
}

fn callable_signature(
    program: &CheckedProgram,
    declaration: lace_sema::DeclRef,
) -> &CallableSignature {
    let record = program
        .semantic_database()
        .record(SemanticQuery::CallableSignature(declaration))
        .expect("checking should retain the operation's callable-signature query");
    let SemanticFact::CallableSignature(signature) = record.fact() else {
        panic!("the operation declaration should publish a callable-signature fact");
    };
    signature
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("function `{name}` should exist"))
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain exactly one return statement");
    };
    let expression = identity_coercion_operand(statement.expression());
    let HIRExpression::Call(call) = expression else {
        panic!("the fixture function should return one checked direct call");
    };
    call
}

fn identity_coercion_operand(expression: &HIRExpression) -> &HIRExpression {
    match expression {
        HIRExpression::Coercion(coercion) => coercion.operand(),
        expression => expression,
    }
}

fn carrier_type(program: &CheckedProgram, carrier: TargetCarrier) -> lace_sema::CheckedTypeTerm {
    program
        .target_facilities()
        .carrier(carrier)
        .expect("the C carrier should authenticate")
        .checked_type()
}

fn check_c_program(c_source: &str, primary_source: &str) -> CheckedProgram {
    check_c_program_result(c_source, primary_source)
        .expect("the complete C target-operation fixture should check")
}

fn check_c_program_result(
    c_source: &str,
    primary_source: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    check_environment_program_result(EnvironmentModuleRole::C, "C", c_source, primary_source)
}

fn check_posix_program_result(
    posix_source: &str,
    primary_source: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    check_environment_program_result(
        EnvironmentModuleRole::POSIX,
        "POSIX",
        posix_source,
        primary_source,
    )
}

fn check_environment_program_result(
    role: EnvironmentModuleRole,
    module_name: &str,
    environment_source: &str,
    primary_source: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let environment = parse_plain_module(
        &mut sources,
        "compiler-target-operation-source.lace",
        environment_source,
    )
    .expect("the target-operation component should parse");
    let primary = parse_plain_module(&mut sources, "primary.lace", primary_source)
        .expect("the target-operation contract source should parse");
    let environment_chunks = [ModuleSyntaxInput::new(11, environment.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        role,
        LogicalModuleSyntaxInput::new(module_name, &environment_chunks),
    )];
    let known_modules = [KnownEnvironmentModule::new(role, module_name)];
    let available_modules = [role];

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
}

fn semantic_error(failure: SemanticProgramCheckError) -> lace_sema::SemanticError {
    let SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("the test fixture should have valid compiler integration structure");
    };
    error
}
