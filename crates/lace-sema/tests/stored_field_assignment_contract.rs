//! Public semantic contracts for assignment through nominal stored-field places.
//!
//! These fixtures exercise stored-field assignment through local-rooted place
//! paths. Every edge retains exact nominal identity, type, mutability, and
//! source evidence; the terminal stored type then supplies the sole context for
//! the replacement expression. Invalid roots, missing fields, and read-only
//! path components stop that process before the right-hand side is checked.
//!

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};
use lace_diagnostics::{Diagnostic, Label};
use lace_literate::TokenRange;
use lace_sema::KernelSyntaxInput;
use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, CheckedProgram, DeclContentKind, FieldID,
    HIRAssignmentStatement, HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction,
    HIRPlace, HIRStatement, ModuleSyntaxInput, NameLookup, PreludeSyntaxInput, SemanticError,
    StoredFieldMutability, StructID, TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::ModuleSyntax;

#[test]
fn nested_assignments_retain_the_exact_writable_path_and_logical_unit_value() {
    let source = "struct Leaf { var value: Int32\nvar in: Unit }\n\
                  struct Branch { var leaf: Leaf }\n\
                  func update(input: Branch, replacement: Int32) -> Unit {\n\
                      var local: Branch = input\n\
                      local.leaf.value = replacement\n\
                      local.leaf.in = ()\n\
                      return\n\
                  }\n";
    let checked = check(source);
    let function = get_function_named(&checked, "update");
    let [HIRStatement::Binding(binding), HIRStatement::Assignment(value_assignment), HIRStatement::Assignment(unit_assignment), HIRStatement::Return(_)] =
        function.body().statements()
    else {
        panic!("update should retain its binding, two field writes, and return");
    };
    let local = binding
        .pattern()
        .introduced_local()
        .expect("local should introduce the root place");
    let branch = get_struct_named(&checked, "Branch");
    let leaf = get_struct_named(&checked, "Leaf");
    let leaf_field = get_field_named(&checked, branch, "leaf");
    let value_field = get_field_named(&checked, leaf, "value");
    let unit_field = get_field_named(&checked, leaf, "in");

    let value_place = get_stored_field_destination(value_assignment);
    assert_eq!(value_place.root_local().binding(), local.id());
    assert_span_text(value_place.span(), source, "local.leaf.value");
    assert!(value_place.capabilities().is_readable());
    assert!(value_place.capabilities().is_writable());
    let [outer_edge, value_edge] = value_place.projections() else {
        panic!("the destination should retain both projection edges");
    };
    let outer_edge = outer_edge
        .as_stored_field()
        .expect("the outer edge should select a nominal field");
    let value_edge = value_edge
        .as_stored_field()
        .expect("the terminal edge should select a nominal field");
    assert_eq!(outer_edge.field(), leaf_field);
    assert_eq!(outer_edge.mutability(), StoredFieldMutability::Mutable);
    assert_span_text(outer_edge.member_span(), source, "leaf");
    assert_eq!(value_edge.field(), value_field);
    assert_eq!(value_edge.mutability(), StoredFieldMutability::Mutable);
    assert_span_text(value_edge.member_span(), source, "value");
    assert_eq!(value_place.stored_type(), checked.types().int32());
    assert_eq!(
        value_assignment.value().checked_type(),
        checked.types().int32()
    );

    let unit_place = get_stored_field_destination(unit_assignment);
    assert_eq!(unit_place.root_local().binding(), local.id());
    assert_eq!(
        unit_place
            .projections()
            .last()
            .and_then(|projection| projection.as_stored_field())
            .expect("the terminal edge should select a nominal field")
            .field(),
        unit_field
    );
    assert_eq!(unit_place.stored_type(), checked.types().unit());
    assert_eq!(
        unit_assignment.value().checked_type(),
        checked.types().unit()
    );
    assert!(matches!(
        strip_identity_coercions(unit_assignment.value()),
        HIRExpression::Unit(_)
    ));
}

#[test]
fn the_terminal_field_type_selects_and_retains_one_rhs_conversion() {
    let source = "struct WideBox { var value: Int }\n\
                  func widen(input: WideBox, replacement: Int32) -> Int {\n\
                      var local: WideBox = input\n\
                      local.value = replacement\n\
                      return local.value\n\
                  }\n";
    let checked = PreludeFixture::new(source)
        .check()
        .expect("the embedded prelude should provide Int32-to-Int conversion");
    let assignment = get_assignment_statement_at(get_function_named(&checked, "widen"), 1);
    let place = get_stored_field_destination(assignment);
    let HIRExpression::Coercion(coercion) = assignment.value() else {
        panic!("the replacement should retain its selected contextual conversion");
    };
    let TypeConvertibilityWitness::UserDefined(witness) = coercion.witness() else {
        panic!("Int32-to-Int should use the prelude conversion implementation");
    };

    assert_eq!(place.stored_type(), checked.types().int());
    assert_eq!(witness.source_type(), checked.types().int32());
    assert_eq!(witness.destination_type(), checked.types().int());
    assert_eq!(coercion.operand().checked_type(), checked.types().int32());
}

#[test]
fn a_rhs_read_preserves_the_old_destination_path() {
    let source = "struct Counter { var value: Int32 }\n\
                  func next(value: Int32) -> Int32 { return value }\n\
                  func advance(input: Counter) -> Int32 {\n\
                      var local: Counter = input\n\
                      local.value = next(local.value)\n\
                      return local.value\n\
                  }\n";
    let checked = check(source);
    let assignment = get_assignment_statement_at(get_function_named(&checked, "advance"), 1);
    let destination = get_stored_field_destination(assignment);
    let call = get_call_expression(assignment.value());
    let [argument] = call.arguments() else {
        panic!("next should receive the old projected value");
    };
    let HIRExpression::PlaceRead(read) = strip_identity_coercions(argument.value()) else {
        panic!("the call argument should read the projected place");
    };

    let HIRPlace::Projected(read_place) = read.place() else {
        panic!("the old value should be read through the same field path");
    };
    assert_eq!(
        read_place.root_local().binding(),
        destination.root_local().binding()
    );
    assert_eq!(
        read_place
            .projections()
            .iter()
            .map(|edge| {
                edge.as_stored_field()
                    .expect("this contract uses nominal field paths")
                    .field()
            })
            .collect::<Vec<_>>(),
        destination
            .projections()
            .iter()
            .map(|edge| {
                edge.as_stored_field()
                    .expect("this contract uses nominal field paths")
                    .field()
            })
            .collect::<Vec<_>>()
    );
    assert_eq!(read_place.stored_type(), destination.stored_type());
}

#[test]
fn immutable_roots_and_fields_stop_before_rhs_lookup() {
    struct Case {
        source: &'static str,
        message: &'static str,
        primary_text: &'static str,
        secondary_text: Option<&'static str>,
    }
    let cases = [
        Case {
            source: "struct Leaf { var value: Int32 }\nstruct Outer { var leaf: Leaf }\nfunc bad(input: Outer) -> Unit { let local = input\nlocal.leaf.value = missing_rhs\nreturn }\n",
            message: "cannot assign through immutable local `local`",
            primary_text: "local",
            secondary_text: None,
        },
        Case {
            source: "struct Leaf { var value: Int32 }\nstruct Outer { let leaf: Leaf }\nfunc bad(input: Outer) -> Unit { var local = input\nlocal.leaf.value = missing_rhs\nreturn }\n",
            message: "cannot assign through immutable field `leaf`",
            primary_text: "leaf",
            secondary_text: Some("leaf"),
        },
        Case {
            source: "struct Leaf { let value: Int32 }\nstruct Outer { var leaf: Leaf }\nfunc bad(input: Outer) -> Unit { var local = input\nlocal.leaf.value = missing_rhs\nreturn }\n",
            message: "cannot assign through immutable field `value`",
            primary_text: "value",
            secondary_text: Some("value"),
        },
    ];

    for case in cases {
        let error = check_error(case.source);
        let diagnostic = only_diagnostic(&error);
        assert_eq!(diagnostic.message(), case.message);
        assert_label_text(diagnostic.primary(), case.source, case.primary_text);
        match case.secondary_text {
            Some(expected) => {
                let [secondary] = diagnostic.secondary_labels() else {
                    panic!("an immutable field should identify its declaration");
                };
                assert_label_text(secondary, case.source, expected);
            }
            None => assert!(diagnostic.secondary_labels().is_empty()),
        }
    }
}

#[test]
fn parameter_call_and_construction_bases_remain_values_not_places() {
    let cases = [
        "struct Box { var value: Int32 }\nfunc bad(input: Box) -> Unit { input.value = missing_rhs\nreturn }\n",
        "struct Box { var value: Int32 }\nfunc make() -> Box { return Box(value: 0) }\nfunc bad() -> Unit { make().value = missing_rhs\nreturn }\n",
        "struct Box { var value: Int32 }\nfunc bad() -> Unit { Box(value: 0).value = missing_rhs\nreturn }\n",
    ];

    for source in cases {
        let error = check_error(source);
        let diagnostic = only_diagnostic(&error);
        assert_eq!(
            diagnostic.message(),
            "assignment destination must be a writable place"
        );
        assert_eq!(
            diagnostic.primary().message(),
            "this aggregate projection starts from a value rather than a place"
        );
    }
}

#[test]
fn destination_lookup_errors_own_recovery_and_suppress_rhs_diagnostics() {
    let unknown_source = "struct Box { var value: Int32 }\nfunc bad(input: Box) -> Unit { var local = input\nlocal.missing = missing_rhs\nreturn }\n";
    let unknown = check_error(unknown_source);
    let diagnostic = only_diagnostic(&unknown);
    assert_eq!(
        diagnostic.message(),
        "`Box` has no visible stored field `missing`"
    );
    assert_label_text(diagnostic.primary(), unknown_source, "missing");

    let poisoned_source =
        "func bad() -> Unit { var local = []\nlocal.value = missing_rhs\nreturn }\n";
    let poisoned = check_error(poisoned_source);
    let diagnostic = only_diagnostic(&poisoned);
    assert_eq!(
        diagnostic.message(),
        "cannot infer the element type of an empty array literal"
    );
    assert_label_text(diagnostic.primary(), poisoned_source, "[]");
}

#[test]
fn the_terminal_stored_type_owns_rhs_mismatch_diagnostics() {
    let source = "struct Box { var value: Int32 }\nfunc bad(input: Box) -> Unit { var local = input\nlocal.value = ()\nreturn }\n";
    let error = check_error(source);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(diagnostic.message(), "expected `Int32`, found `Unit`");
    assert_label_text(diagnostic.primary(), source, "()");
}

fn get_stored_field_destination(
    assignment: &HIRAssignmentStatement,
) -> &lace_sema::HIRProjectedPlace {
    let HIRPlace::Projected(place) = assignment.destination() else {
        panic!("the assignment destination should retain its stored-field path");
    };
    place
}

fn get_assignment_statement_at(function: &HIRFunction, index: usize) -> &HIRAssignmentStatement {
    let Some(HIRStatement::Assignment(assignment)) = function.body().statements().get(index) else {
        panic!("statement {index} should be a checked assignment");
    };
    assignment
}

fn get_call_expression(expression: &HIRExpression) -> &HIRCallExpression {
    let HIRExpression::Call(call) = strip_identity_coercions(expression) else {
        panic!("the expression should retain its selected direct call");
    };
    call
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

fn get_function_named<'program>(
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

fn get_struct_named(program: &CheckedProgram, name: &str) -> StructID {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("the fixture should contain one nominal struct named `{name}`");
    };
    let content = program
        .declarations()
        .content(candidate.declaration().content())
        .expect("the nominal lookup result should resolve");
    let DeclContentKind::Struct(structure) = content.kind() else {
        panic!("`{name}` should denote nominal struct content");
    };
    structure.struct_id()
}

fn get_field_named(program: &CheckedProgram, owner: StructID, name: &str) -> FieldID {
    program
        .structs()
        .field_named(owner, name)
        .expect("the nominal owner should resolve")
        .unwrap_or_else(|| panic!("the fixture should contain field `{name}`"))
        .id()
}

fn check(source: &str) -> CheckedProgram {
    let module = parse_module(source);
    check_module(module.kernel_input(), module.module())
        .expect("the stored-field assignment should check")
}

fn check_error(source: &str) -> SemanticError {
    let module = parse_module(source);
    check_module(module.kernel_input(), module.module())
        .expect_err("the stored-field assignment should fail")
}

fn only_diagnostic(error: &SemanticError) -> &Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "one destination defect should produce one diagnostic, got {:#?}",
            error.diagnostics()
        );
    };
    diagnostic
}

fn assert_span_text(span: Span, source: &str, expected: &str) {
    let start = span.start().offset();
    let end = span.end().offset();
    assert_eq!(&source[start..end], expected);
}

fn assert_label_text(label: &Label, source: &str, expected: &str) {
    assert_span_text(label.span(), source, expected);
}

fn parse_module(source: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), source)
}

fn parse_source(sources: &SourceManager, source_id: lace_source::SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module).expect("test source should parse")
}

struct PreludeFixture {
    _sources: SourceManager,
    kernel: lace_frontend_test_support::ParsedPlainModule,
    prelude: ModuleSyntax,
    user: ModuleSyntax,
}

impl PreludeFixture {
    fn new(user_source: &str) -> Self {
        let mut sources = SourceManager::new();
        let kernel = parse_standard_kernel(&mut sources);
        let prelude_source =
            sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
        let user_source = sources.add_source("stored-field-conversion-contract.lace", user_source);
        let prelude = parse_source(&sources, prelude_source);
        let user = parse_source(&sources, user_source);

        Self {
            _sources: sources,
            kernel,
            prelude,
            user,
        }
    }

    fn check(&self) -> Result<CheckedProgram, SemanticError> {
        check_modules_with_prelude_and_scraps(
            KernelSyntaxInput::new(self.kernel.module()),
            PreludeSyntaxInput::new(&self.prelude),
            &[ModuleSyntaxInput::new(0, &self.user)],
            &[],
            &[],
        )
    }
}
