//! Public lowering contract for checked, representation-preserving coercions.
//!
//! Semantic analysis records why an already-checked expression satisfies its
//! expected type. Lowering must consume that evidence without repeating type
//! relation search or obscuring diagnostics owned by the expression inside the
//! coercion.

use lace_literate::TokenRange;
use lace_sema::{HIRDeclaration, HIRExpression, HIRStatement, TypeConvertibilityWitness};
use lace_source::{BytePosition, SourceManager};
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

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("coercion-lowering-contract.lace", text);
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
