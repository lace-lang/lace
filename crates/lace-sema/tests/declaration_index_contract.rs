//! Public contracts for indexed declaration identity and module-scope lookup.
//!
//! These tests deliberately observe semantic declarations only through
//! `lace_sema`'s public API. They protect the distinction between a name (which
//! may denote several declarations) and the stable declaration references that
//! checked HIR uses to identify one declaration.

use lace_literate::TokenRange;
use lace_sema::{check_module, HIRDeclaration, HIRFunction, NameLookup};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn overloaded_lookup_preserves_distinct_declaration_identities() {
    let module = parse_module(
        "func choose() -> Int32\n\
         {\n\
             return 0\n\
         }\n\
         func choose(value: Int32) -> Int32\n\
         {\n\
             return 1\n\
         }\n",
    );

    let checked = check_module(&module).expect("both overloads should pass semantic analysis");
    let declarations = checked.declarations();
    let NameLookup::Overloaded(overloads) = declarations.lookup(checked.module_scope(), "choose")
    else {
        panic!("two declarations named `choose` should form an overload set");
    };

    assert_eq!(overloads.candidates().len(), 2);

    let first_declaration = overloads.candidates()[0].declaration();
    let second_declaration = overloads.candidates()[1].declaration();
    assert_ne!(first_declaration.content(), second_declaration.content());

    let first_content = declarations
        .content(first_declaration.content())
        .expect("the first declaration reference should address indexed content");
    let second_content = declarations
        .content(second_declaration.content())
        .expect("the second declaration reference should address indexed content");
    assert_ne!(first_content.binding(), second_content.binding());

    declarations
        .binding(first_content.binding())
        .expect("the first content should belong to an indexed binding");
    declarations
        .binding(second_content.binding())
        .expect("the second content should belong to an indexed binding");

    for declaration in [first_declaration, second_declaration] {
        assert!(
            declarations
                .substitution_environment(declaration.substitutions())
                .expect("a declaration reference should use an indexed substitution environment")
                .is_empty(),
            "an unspecialized top-level declaration should have no substitutions"
        );
    }
}

#[test]
fn unique_lookup_returns_a_structured_candidate() {
    let module = parse_module(
        "func identity(value: Int32) -> Int32\n\
         {\n\
             return 0\n\
         }\n",
    );

    let checked = check_module(&module).expect("the function should pass semantic analysis");
    let NameLookup::Unique(candidate) = checked
        .declarations()
        .lookup(checked.module_scope(), "identity")
    else {
        panic!("a single declaration named `identity` should be a unique lookup result");
    };

    let declaration = candidate.declaration();
    assert!(checked
        .declarations()
        .content(declaration.content())
        .is_some());
    assert!(checked
        .declarations()
        .substitution_environment(declaration.substitutions())
        .expect("the candidate should carry an indexed substitution environment")
        .is_empty());
}

#[test]
fn hir_functions_refer_to_the_same_declarations_as_lookup() {
    let module = parse_module(
        "func choose() -> Int32\n\
         {\n\
             return 0\n\
         }\n\
         func choose(value: Int32) -> Int32\n\
         {\n\
             return 1\n\
         }\n\
         func identity(value: Int32) -> Int32\n\
         {\n\
             return 2\n\
         }\n",
    );

    let checked = check_module(&module).expect("the functions should pass semantic analysis");
    let declarations = checked.declarations();
    let functions = checked.modules()[0]
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) => Some(function),
            HIRDeclaration::Generic(_) => None,
        })
        .collect::<Vec<_>>();

    let NameLookup::Overloaded(choose_overloads) =
        declarations.lookup(checked.module_scope(), "choose")
    else {
        panic!("the two `choose` functions should form an overload set");
    };
    for candidate in choose_overloads.candidates() {
        assert!(functions.iter().any(|function| {
            function.declaration_content() == candidate.declaration().content()
        }));
    }

    let NameLookup::Unique(identity_candidate) =
        declarations.lookup(checked.module_scope(), "identity")
    else {
        panic!("the `identity` function should have a unique lookup result");
    };
    let identity_function = functions
        .iter()
        .find(|function| function.name() == "identity")
        .expect("checked HIR should contain the `identity` function");
    assert_eq!(
        identity_function.declaration_content(),
        identity_candidate.declaration().content()
    );
}

#[test]
fn declaration_ids_cannot_resolve_in_a_different_program_owner() {
    let first_module = parse_module("func first() -> Int32 { return 0 }\n");
    let second_module = parse_module("func second() -> Int32 { return 0 }\n");
    let first = check_module(&first_module).expect("the first program should check");
    let second = check_module(&second_module).expect("the second program should check");
    let foreign_content = first_ordinary_function(&second).declaration_content();

    assert!(first.declarations().content(foreign_content).is_none());
}

#[test]
fn duplicate_runtime_parameter_names_are_diagnosed_at_their_bindings() {
    let text = "func invalid(value: Int32, value: Int32) -> Int32 { return value }\n";
    let module = parse_module(text);
    let error = check_module(&module).expect_err("runtime parameter names must be unique");
    let first_offset = text.find("value").unwrap();
    let second_offset = text.rfind("value: Int32").unwrap();

    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "duplicate function parameter `value`"
    );
    assert_eq!(
        error.diagnostics()[0].primary().span().start().offset(),
        second_offset
    );
    assert_eq!(error.diagnostics()[0].secondary_labels().len(), 1);
    assert_eq!(
        error.diagnostics()[0].secondary_labels()[0]
            .span()
            .start()
            .offset(),
        first_offset
    );
}

fn first_ordinary_function(program: &lace_sema::CheckedProgram) -> &HIRFunction {
    let Some(HIRDeclaration::Function(function)) = program.modules()[0].declarations().first()
    else {
        panic!("expected an ordinary function declaration");
    };

    function
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("declaration-index-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed_code_block =
        lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed_code_block);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk)
        .expect("test source should parse as a module")
}
