//! Black-box semantic contracts for nominal memberwise construction.
//!
//! A type-name call selects the struct-owned synthetic constructor directly;
//! it does not fabricate an ordinary function declaration or enter overload
//! resolution. Required field labels are matched completely before any value
//! expression is checked. Successful HIR therefore retains the canonical
//! constructor, exact owner-qualified fields, and declaration/evaluation order
//! while source labels disappear.
//!
//! Diagnostic contracts below prove that the pure matcher keeps token-level
//! call evidence and that contextual type checking adds the field declaration
//! which imposed the expected type.
//!

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, DeclContentKind, HIRDeclaration, HIRExpression, HIRFunction,
    HIRStatement, NameLookup, SemanticError, StructID, TypeConvertibilityWitness,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::ModuleSyntax;

#[test]
fn alias_and_keyword_labels_preserve_exact_constructor_and_field_identities() {
    let source = "struct Empty {}\n\
                  struct Pair {\n\
                      let in: Int32\n\
                      let this: Unit\n\
                      let empty: Empty\n\
                  }\n\
                  alias PairAlias = Pair\n\
                  func first() -> Int32 { return 1 }\n\
                  func make() -> Pair {\n\
                      return PairAlias(in: first(), this: (), empty: Empty())\n\
                  }\n";
    let checked = check(source);
    let pair = struct_named(&checked, "Pair");
    let empty = struct_named(&checked, "Empty");
    let pair_signature = checked
        .struct_signature(pair)
        .expect("Pair should retain its checked memberwise signature");
    let construction = returned_construction(function_named(&checked, "make"));

    assert_eq!(construction.callee_spelling(), "PairAlias");
    assert_eq!(
        construction.constructor(),
        pair_signature.constructor().constructor()
    );
    assert_eq!(construction.checked_type(), pair_signature.checked_type());
    let [in_value, this_value, empty_value] = construction.initializers() else {
        panic!("PairAlias construction should initialize all three stored fields");
    };
    for (initializer, parameter) in construction
        .initializers()
        .iter()
        .zip(pair_signature.constructor().parameters())
    {
        assert_eq!(initializer.field(), parameter.field());
        assert_eq!(initializer.value().checked_type(), parameter.checked_type());
    }

    let HIRExpression::Call(first_call) = strip_identity_coercions(in_value.value()) else {
        panic!("the first initializer should remain one ordinary function call");
    };
    assert_eq!(first_call.callee_name(), "first");
    assert!(matches!(
        strip_identity_coercions(this_value.value()),
        HIRExpression::Unit(_)
    ));
    let HIRExpression::StructConstruction(empty_construction) =
        strip_identity_coercions(empty_value.value())
    else {
        panic!("the final initializer should remain nested nominal construction");
    };
    assert_eq!(empty_construction.constructor().owner(), empty);
    assert!(empty_construction.initializers().is_empty());
}

#[test]
fn equal_shaped_structs_and_zero_field_values_remain_nominally_distinct() {
    let checked = check(
        "struct Left { let value: Int32 }\n\
         struct Right { let value: Int32 }\n\
         struct Empty {}\n\
         func left() -> Left { return Left(value: 1) }\n\
         func right() -> Right { return Right(value: 2) }\n\
         func empty() -> Empty { return Empty() }\n",
    );
    let left = returned_construction(function_named(&checked, "left"));
    let right = returned_construction(function_named(&checked, "right"));
    let empty = returned_construction(function_named(&checked, "empty"));

    assert_ne!(left.constructor(), right.constructor());
    assert_ne!(
        left.initializers()[0].field(),
        right.initializers()[0].field()
    );
    assert_ne!(left.checked_type(), right.checked_type());
    assert!(empty.initializers().is_empty());
}

#[test]
fn constructor_label_failures_precede_initializer_elaboration() {
    let text = "struct Point { let x: Int32\n let y: Int32 }\n\
                func make() -> Point { return Point(y: missing, x: unknown) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "argument labels are out of declaration order"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "label `y` appears before required label `x`"
    );
    assert_label_text(diagnostic.primary(), text, "y");
    let [field] = diagnostic.secondary_labels() else {
        panic!("the ordering diagnostic should identify the blocking stored field");
    };
    assert_eq!(field.message(), "required stored field declared here");
    assert_label_text(field, text, "x");
}

#[test]
fn an_active_local_shadows_the_nominal_constructor_without_fallback() {
    let text = "struct Point { let x: Int32 }\n\
                func make() -> Point {\n\
                    let Point: Int32 = 0\n\
                    return Point(x: 1)\n\
                }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "cannot call local binding `Point` yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "calls through local values are not implemented yet"
    );
    assert_label_text(diagnostic.primary(), text, "Point");
}

#[test]
fn constructor_diagnostics_retain_call_and_field_declaration_evidence() {
    struct Case {
        call: &'static str,
        message: &'static str,
        primary_message: &'static str,
        primary_text: &'static str,
        secondary_message: &'static str,
        secondary_text: &'static str,
    }

    let cases = [
        Case {
            call: "Point(1, y: 2)",
            message: "missing argument label `x`",
            primary_message: "this argument must be labeled `x`",
            primary_text: "1",
            secondary_message: "required stored field declared here",
            secondary_text: "x",
        },
        Case {
            call: "Point(z: 1, y: 2)",
            message: "unexpected argument label `z`",
            primary_message: "this argument must use label `x`",
            primary_text: "z",
            secondary_message: "required stored field declared here",
            secondary_text: "x",
        },
        Case {
            call: "Point(y: 2, x: 1)",
            message: "argument labels are out of declaration order",
            primary_message: "label `y` appears before required label `x`",
            primary_text: "y",
            secondary_message: "required stored field declared here",
            secondary_text: "x",
        },
        Case {
            call: "Point(x: true, y: 2)",
            message: "expected `Int32`, found `Bool`",
            primary_message: "expression has the wrong type",
            primary_text: "true",
            secondary_message: "stored field type declared here",
            secondary_text: ": Int32",
        },
    ];

    for case in cases {
        let text = format!(
            "struct Point {{ let x: Int32\n let y: Int32 }}\nfunc make() -> Point {{ return {} }}\n",
            case.call,
        );
        let error = check_error(&text);
        let diagnostic = only_diagnostic(&error);

        assert_eq!(diagnostic.severity(), Severity::Error);
        assert_eq!(diagnostic.message(), case.message);
        assert_eq!(diagnostic.primary().message(), case.primary_message);
        assert_label_text(diagnostic.primary(), &text, case.primary_text);
        let [secondary] = diagnostic.secondary_labels() else {
            panic!(
                "constructor diagnostic `{}` should retain one declaration label",
                case.message
            );
        };
        assert_eq!(secondary.message(), case.secondary_message);
        assert_label_text(secondary, &text, case.secondary_text);
    }
}

#[test]
fn missing_extra_and_duplicate_initializers_have_distinct_source_ownership() {
    let missing_text = "struct Point { let x: Int32\n let y: Int32 }\n\
                        func make() -> Point { return Point(x: 1) }\n";
    let missing = check_error(missing_text);
    let diagnostic = only_diagnostic(&missing);
    assert_eq!(
        diagnostic.message(),
        "memberwise constructor `Point` expects 2 arguments, but 1 was provided"
    );
    assert_label_text(diagnostic.primary(), missing_text, ")");
    let [missing_field] = diagnostic.secondary_labels() else {
        panic!("missing construction should identify the first omitted field");
    };
    assert_label_text(missing_field, missing_text, "y");

    let extra_text = "struct Point { let x: Int32\n let y: Int32 }\n\
                      func make() -> Point { return Point(x: 1, y: 2, 3) }\n";
    let extra = check_error(extra_text);
    let diagnostic = only_diagnostic(&extra);
    assert_eq!(
        diagnostic.message(),
        "memberwise constructor `Point` expects 2 arguments, but 3 were provided"
    );
    assert_label_text(diagnostic.primary(), extra_text, "3");
    let [structure] = diagnostic.secondary_labels() else {
        panic!("excess construction should identify the nominal declaration");
    };
    assert_label_text(structure, extra_text, "Point");

    let duplicate_text = "struct Point { let x: Int32\n let y: Int32 }\n\
                          func make() -> Point { return Point(x: 1, x: 2) }\n";
    let duplicate = check_error(duplicate_text);
    let diagnostic = only_diagnostic(&duplicate);
    assert_eq!(diagnostic.message(), "duplicate written label `x`");
    assert_label_text(diagnostic.primary(), duplicate_text, "x");
    let [first_written] = diagnostic.secondary_labels() else {
        panic!("duplicate labels should retain their first written occurrence");
    };
    assert_eq!(first_written.message(), "first written here");
    assert_label_text(first_written, duplicate_text, "x");
    assert_ne!(diagnostic.primary().span(), first_written.span());
}

#[test]
fn independently_wrong_field_values_keep_ordered_annotation_evidence() {
    let text = "struct Point { let x: Int32\n let y: Int32 }\n\
                func make() -> Point { return Point(x: true, y: false) }\n";
    let error = check_error(text);
    let [first, second] = error.diagnostics() else {
        panic!("both independently wrong field values should be diagnosed");
    };

    for (diagnostic, value_text) in [(first, "true"), (second, "false")] {
        assert_eq!(diagnostic.message(), "expected `Int32`, found `Bool`");
        assert_label_text(diagnostic.primary(), text, value_text);
        let [field_type] = diagnostic.secondary_labels() else {
            panic!("each mismatch should retain its own field annotation");
        };
        assert_eq!(field_type.message(), "stored field type declared here");
        assert_label_text(field_type, text, ": Int32");
    }
    assert!(
        first.secondary_labels()[0].span().start() < second.secondary_labels()[0].span().start(),
        "diagnostics and field evidence should remain in declaration order",
    );
}

fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(&module).expect("the valid construction fixture should check")
}

fn check_error(text: &str) -> SemanticError {
    let module = parse_module(text);
    check_module(&module).expect_err("the invalid construction should be diagnosed")
}

fn only_diagnostic(error: &SemanticError) -> &Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("one construction defect should produce one focused diagnostic");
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

fn returned_construction(function: &HIRFunction) -> &lace_sema::HIRStructConstructionExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain exactly one return statement");
    };
    let HIRExpression::StructConstruction(construction) =
        strip_identity_coercions(statement.expression())
    else {
        panic!("the function should return one dedicated struct construction");
    };
    construction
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

fn assert_label_text(label: &Label, source: &str, expected: &str) {
    let start = label.span().start().offset();
    let end = label.span().end().offset();
    assert_eq!(&source[start..end], expected);
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("struct-construction-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span: Span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
