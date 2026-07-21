//! Black-box semantic contracts for nominal stored-field projection.
//!
//! Member lookup uses the base value's canonical nominal type and preserves
//! one exact owner-qualified `FieldID` per projection edge. A local base stays
//! a place until its value consumer introduces `HIRPlaceRead`; a parameter,
//! call result, construction, or other value base instead forms a dedicated
//! projection expression and can never acquire place capabilities.
//!
//! These contracts intentionally keep logical `Unit` projection visible. Its
//! eventual zero-sized LLVM representation is a backend concern, not semantic
//! permission to erase the selected field or its typed value.

use lace_diagnostics::{Diagnostic, Label};
use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, DeclContentKind, FieldID, HIRDeclaration, HIRExpression,
    HIRFunction, HIRPlace, HIRStatement, NameLookup, SemanticError, StoredFieldMutability,
    StructID, TypeConvertibilityWitness,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::ModuleSyntax;

#[test]
fn a_local_nested_projection_retains_its_root_exact_path_and_capabilities() {
    let source = "struct Inner { var in: Unit }\n\
                  struct Outer { var inner: Inner }\n\
                  func read(input: Outer) -> Unit {\n\
                      var local: Outer = input\n\
                      return local.inner.in\n\
                  }\n";
    let checked = check(source);
    let outer = struct_named(&checked, "Outer");
    let inner = struct_named(&checked, "Inner");
    let outer_field = field_named(&checked, outer, "inner");
    let unit_field = field_named(&checked, inner, "in");
    let expression = returned_expression(function_named(&checked, "read"));
    let HIRExpression::PlaceRead(read) = strip_identity_coercions(expression) else {
        panic!("a local-rooted field chain should be read from one durable place");
    };
    let HIRPlace::StoredField(place) = read.place() else {
        panic!("the read should retain its stored-field place path");
    };

    assert_eq!(place.root_local().binding().ordinal(), 0);
    assert_span_text(place.span(), source, "local.inner.in");
    assert_eq!(place.stored_type(), checked.types().unit());
    assert!(place.capabilities().is_readable());
    assert!(place.capabilities().is_writable());
    let [outer_projection, unit_projection] = place.projections() else {
        panic!("the place should retain both nominal projection edges");
    };
    assert_eq!(outer_projection.field(), outer_field);
    assert_eq!(
        outer_projection.mutability(),
        StoredFieldMutability::Mutable
    );
    assert_span_text(outer_projection.member_span(), source, "inner");
    assert_eq!(unit_projection.field(), unit_field);
    assert_eq!(unit_projection.mutability(), StoredFieldMutability::Mutable);
    assert_span_text(unit_projection.member_span(), source, "in");
    assert_eq!(unit_projection.stored_type(), checked.types().unit());
}

#[test]
fn an_immutable_intermediate_field_makes_the_complete_place_read_only() {
    let checked = check(
        "struct Inner { var value: Int32 }\n\
         struct Outer { let inner: Inner }\n\
         func read(input: Outer) -> Int32 {\n\
             var local: Outer = input\n\
             return local.inner.value\n\
         }\n",
    );
    let HIRExpression::PlaceRead(read) =
        strip_identity_coercions(returned_expression(function_named(&checked, "read")))
    else {
        panic!("the nested local projection should remain a place read");
    };

    assert!(read.place().capabilities().is_readable());
    assert!(!read.place().capabilities().is_writable());
}

#[test]
fn parameter_and_temporary_bases_form_value_projections_without_place_meaning() {
    let checked = check(
        "struct Inner { let value: Int32 }\n\
         struct Outer { let inner: Inner }\n\
         func identity(value: Outer) -> Outer { return value }\n\
         func parameter(input: Outer) -> Int32 { return input.inner.value }\n\
         func temporary(input: Outer) -> Int32 {\n\
             return identity(input).inner.value\n\
         }\n\
         func construction() -> Int32 {\n\
             return Outer(inner: Inner(value: 1)).inner.value\n\
         }\n",
    );
    let outer = struct_named(&checked, "Outer");
    let inner = struct_named(&checked, "Inner");
    let outer_field = field_named(&checked, outer, "inner");
    let value_field = field_named(&checked, inner, "value");

    for name in ["parameter", "temporary", "construction"] {
        let HIRExpression::StoredFieldProjection(value) =
            strip_identity_coercions(returned_expression(function_named(&checked, name)))
        else {
            panic!("`{name}` should end in a value projection rather than a place");
        };
        assert_eq!(value.field(), value_field);
        let HIRExpression::StoredFieldProjection(inner_value) = value.base() else {
            panic!("`{name}` should preserve the nested value projection");
        };
        assert_eq!(inner_value.field(), outer_field);
        assert!(matches!(
            inner_value.base(),
            HIRExpression::ParameterReference(_)
                | HIRExpression::Call(_)
                | HIRExpression::StructConstruction(_)
        ));
    }
}

#[test]
fn aliases_keyword_members_unit_and_equal_shapes_keep_canonical_identity() {
    let checked = check(
        "struct Left { let in: Unit }\n\
         struct Right { let in: Unit }\n\
         alias LeftAlias = Left\n\
         func left(value: LeftAlias) -> Unit { return value.in }\n\
         func right(value: Right) -> Unit { return value.in }\n",
    );
    let left_field = field_named(&checked, struct_named(&checked, "Left"), "in");
    let right_field = field_named(&checked, struct_named(&checked, "Right"), "in");
    let left = returned_value_projection(function_named(&checked, "left"));
    let right = returned_value_projection(function_named(&checked, "right"));

    assert_eq!(left.field(), left_field);
    assert_eq!(right.field(), right_field);
    assert_ne!(left.field(), right.field());
    assert_eq!(left.checked_type(), checked.types().unit());
    assert_eq!(right.checked_type(), checked.types().unit());
}

#[test]
fn unknown_non_struct_and_positional_members_have_focused_source_evidence() {
    struct Case {
        source: &'static str,
        message: &'static str,
        primary_text: &'static str,
        secondary_text: Option<&'static str>,
    }
    let cases = [
        Case {
            source: "struct Point { let x: Int32 }\nfunc bad(value: Point) -> Int32 { return value.z }\n",
            message: "`Point` has no visible stored field `z`",
            primary_text: "z",
            secondary_text: Some("Point"),
        },
        Case {
            source: "func bad(value: Int32) -> Int32 { return value.z }\n",
            message: "member access on non-struct values is not implemented yet",
            primary_text: "value",
            secondary_text: None,
        },
        Case {
            source: "struct Point { let x: Int32 }\nfunc bad(value: Point) -> Int32 { return value.0 }\n",
            message: "tuple-element access is not implemented yet",
            primary_text: "0",
            secondary_text: None,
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
                    panic!("`{}` should identify its nominal declaration", case.message);
                };
                assert_label_text(secondary, case.source, expected);
            }
            None => assert!(diagnostic.secondary_labels().is_empty()),
        }
    }
}

#[test]
fn a_poisoned_base_does_not_produce_a_member_lookup_cascade() {
    let source = "func bad() -> Int32 { return missing.value }\n";
    let error = check_error(source);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(diagnostic.message(), "unknown name `missing`");
    assert_label_text(diagnostic.primary(), source, "missing");
}

#[test]
fn a_base_that_still_needs_context_fails_without_forcing_an_incomplete_draft() {
    let source = "func bad() -> Int32 { return [].value }\n";
    let error = check_error(source);
    assert_eq!(
        error.diagnostics().len(),
        1,
        "unexpected diagnostics: {:#?}",
        error.diagnostics()
    );
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "cannot infer the element type of an empty array literal"
    );
    assert_label_text(diagnostic.primary(), source, "[]");
}

fn check(text: &str) -> CheckedProgram {
    check_module(&parse_module(text)).expect("the valid stored-field fixture should check")
}

fn check_error(text: &str) -> SemanticError {
    check_module(&parse_module(text)).expect_err("the invalid stored-field access should fail")
}

fn only_diagnostic(error: &SemanticError) -> &Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("one projection defect should produce one focused diagnostic");
    };
    diagnostic
}

fn struct_named(program: &CheckedProgram, name: &str) -> StructID {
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

fn field_named(program: &CheckedProgram, owner: StructID, name: &str) -> FieldID {
    program
        .structs()
        .field_named(owner, name)
        .expect("the nominal owner should resolve")
        .unwrap_or_else(|| panic!("the fixture should contain field `{name}`"))
        .id()
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .modules()
        .iter()
        .flat_map(|module| module.declarations())
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == expected_name => {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    function
        .body()
        .statements()
        .iter()
        .find_map(|statement| match statement {
            HIRStatement::Return(statement) => Some(statement.expression()),
            _ => None,
        })
        .expect("the fixture function should contain one return statement")
}

fn returned_value_projection(
    function: &HIRFunction,
) -> &lace_sema::HIRStoredFieldProjectionExpression {
    let HIRExpression::StoredFieldProjection(projection) =
        strip_identity_coercions(returned_expression(function))
    else {
        panic!("the function should return one value-based stored-field projection");
    };
    projection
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

fn assert_span_text(span: Span, source: &str, expected: &str) {
    let start = span.start().offset();
    let end = span.end().offset();
    assert_eq!(&source[start..end], expected);
}

fn assert_label_text(label: &Label, source: &str, expected: &str) {
    let start = label.span().start().offset();
    let end = label.span().end().offset();
    assert_eq!(&source[start..end], expected);
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("stored-field-projection-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
