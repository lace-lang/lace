//! Public lowering contract for checked, representation-preserving coercions.
//!
//! Semantic analysis records why an already-checked expression satisfies its
//! expected type. Lowering must consume that evidence without repeating type
//! relation search or obscuring diagnostics owned by the expression inside the
//! coercion.

use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, HIRDeclaration, HIRExpression, HIRStatement,
    ModuleSyntaxInput, PreludeSyntaxInput, TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn identity_coercion_lowering_reaches_the_parameter_capability_boundary_once() {
    let text = "func keep(value: Int32) -> Int32 { return value }\n";
    let returned_value_start = text
        .rfind("value")
        .expect("the fixture should contain its returned parameter reference");
    let module = parse_module(text);
    let checked = lace_sema::check_module(&module)
        .expect("a parameter returned under its declared type should check");
    let [checked_module] = checked.modules() else {
        panic!("the source should produce exactly one checked module");
    };
    let [HIRDeclaration::Function(keep)] = checked_module.declarations() else {
        panic!("the source should produce exactly one checked function");
    };
    let [HIRStatement::Return(return_statement)] = keep.body().statements() else {
        panic!("keep should contain exactly one checked return statement");
    };
    let HIRExpression::Coercion(coercion) = return_statement.expression() else {
        panic!("the return context should preserve its selected coercion evidence");
    };
    let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
        panic!("equal checked and expected types should select identity evidence");
    };
    let HIRExpression::ParameterReference(parameter_reference) = coercion.operand() else {
        panic!("the identity coercion should retain the checked parameter operand");
    };

    assert_eq!(identity.type_term(), checked.types().int32());
    assert_eq!(coercion.checked_type(), checked.types().int32());
    assert_eq!(parameter_reference.checked_type(), checked.types().int32());
    assert_eq!(
        parameter_reference.span().start().offset(),
        returned_value_start
    );
    assert_eq!(parameter_reference.span().len(), "value".len());

    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("LIR does not yet map parameter declarations to value IDs");
    let [diagnostic] = error.diagnostics() else {
        panic!("identity coercion lowering should preserve exactly one inner diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "parameter reference cannot be lowered yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "LIR parameter values are not implemented yet"
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        returned_value_start
    );
    assert_eq!(diagnostic.primary().span().len(), "value".len());
    assert!(!diagnostic.message().contains("coercion"));
    assert!(diagnostic.secondary_labels().is_empty());
    assert!(diagnostic.notes().is_empty());
}

#[test]
fn user_defined_coercion_lowering_stops_before_erasing_its_operand() {
    let text = "func caller(value: Int32) -> Int32 { let _ = value as Int; return 0 }\n";
    let conversion_start = text
        .find("value as Int")
        .expect("the fixture should contain its explicit conversion context");
    let checked = check_with_embedded_prelude(text);

    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("LIR cannot yet represent the selected conversion call");
    let [diagnostic] = error.diagnostics() else {
        panic!("lowering should stop once at the executable conversion boundary");
    };

    assert_eq!(
        diagnostic.message(),
        "user-defined implicit conversion cannot be lowered yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "LIR conversion calls are not implemented yet"
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        conversion_start
    );
    assert_eq!(diagnostic.primary().span().len(), "value as Int".len());
    assert!(diagnostic.secondary_labels().is_empty());
    assert!(diagnostic.notes().is_empty());
}

fn check_with_embedded_prelude(text: &str) -> lace_sema::CheckedProgram {
    let mut sources = SourceManager::new();
    let prelude_source = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_source = sources.add_source("coercion-lowering-contract.lace", text);
    let prelude = parse_source(&sources, prelude_source);
    let user = parse_source(&sources, user_source);

    check_modules_with_prelude_and_scraps(
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the embedded prelude and conversion fixture should check")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("coercion-lowering-contract.lace", text);
    parse_source(&sources, source_id)
}

fn parse_source(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("test source should parse as a module")
}
