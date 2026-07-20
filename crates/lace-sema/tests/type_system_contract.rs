//! Public contracts for program-owned semantic types and the universe kernel.
//!
//! These tests obtain semantic types through independent public observations:
//! source declarations, checked HIR, compile-time alias facts, and the checked
//! program's type store.  They intentionally avoid numeric type indexes and
//! private storage details.  A client should be able to reason about what a
//! type means without knowing how the store represents or interns it.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, BuiltinType, CheckedProgram, CheckedTypeTerm, CompileTimeTerm, DeclContentKind,
    HIRDeclaration, HIRFunction, NameLookup, SemanticFact, SemanticQuery, TrueSubtypeRelation,
    TypeData, TypeStoreError, UniverseLevel,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn semantic_type_handles_belong_to_one_checked_program() {
    let first_module = parse_module("func first() -> Int32 { return 0 }\n");
    let second_module = parse_module("func second() -> Int32 { return 0 }\n");
    let first = check_module(&first_module).expect("the first program should check");
    let second = check_module(&second_module).expect("the second program should check");

    let first_return_type = first_ordinary_function(&first).return_type();
    let second_return_type = first_ordinary_function(&second).return_type();

    assert_eq!(first_return_type, first.types().int32());
    assert_eq!(second_return_type, second.types().int32());
    assert_ne!(first_return_type.type_id(), second_return_type.type_id());
    assert!(first.types().data(second_return_type.type_id()).is_none());
    assert!(second.types().data(first_return_type.type_id()).is_none());
}

#[test]
fn builtin_types_are_reached_through_the_ordinary_declaration_graph() {
    let module = parse_module("func main() -> Int32 { return 0 }\n");
    let checked = check_module(&module).expect("the program should check");

    for (name, expected_term, expected_data) in [
        (
            "Type",
            checked.types().type_classifier(),
            TypeData::Builtin(BuiltinType::Type),
        ),
        (
            "Unit",
            checked.types().unit(),
            TypeData::Builtin(BuiltinType::Unit),
        ),
        (
            "Bool",
            checked.types().bool_type(),
            TypeData::Builtin(BuiltinType::Bool),
        ),
        (
            "Int",
            checked.types().int(),
            TypeData::Builtin(BuiltinType::Int),
        ),
        (
            "Int32",
            checked.types().int32(),
            TypeData::Builtin(BuiltinType::Int32),
        ),
    ] {
        let declaration = unique_declaration_named(&checked, name);
        let content = checked
            .declarations()
            .content(declaration.content())
            .expect("a lookup result should address ordinary declaration content");
        let binding = checked
            .declarations()
            .binding(content.binding())
            .expect("builtin content should belong to an ordinary declaration binding");
        let DeclContentKind::BuiltinType(builtin) = content.kind() else {
            panic!("`{name}` should be represented by builtin type content");
        };

        assert_eq!(binding.outermost_content(), declaration.content());
        assert_eq!(builtin.checked_type(), expected_term);
        assert_eq!(
            checked.types().data(expected_term.type_id()),
            Some(expected_data)
        );
    }

    assert_ne!(checked.types().int(), checked.types().int32());
    assert_ne!(checked.types().bool_type(), checked.types().unit());
    assert_ne!(checked.types().bool_type(), checked.types().int());
    assert_ne!(checked.types().bool_type(), checked.types().int32());
    assert_ne!(checked.types().unit(), checked.types().int());
    assert_ne!(checked.types().unit(), checked.types().int32());
    assert_ne!(checked.types().type_classifier(), checked.types().int());
    assert_ne!(checked.types().type_classifier(), checked.types().int32());
}

#[test]
fn type_values_embed_through_semantic_categories_without_changing_identity() {
    let module = parse_module(
        "alias Number = Int32\n\
         func accept(value: Number) -> Number { return 0 }\n",
    );
    let checked = check_module(&module).expect("the alias and function should check");
    let number = unique_declaration_named(&checked, "Number");
    let alias_record = checked
        .semantic_database()
        .record(SemanticQuery::AliasValue(number))
        .expect("the checked alias should retain its compile-time value");
    let SemanticFact::AliasValue(alias_term) = alias_record.fact() else {
        panic!("the alias query should produce a compile-time term");
    };
    let CompileTimeTerm::Concrete(concrete_value) = alias_term else {
        panic!("the alias should reduce to one concrete type value");
    };
    let int32 = checked.types().int32();

    assert_eq!(
        concrete_value.as_type_value(),
        Some(int32.type_id()),
        "the concrete-value boundary should retain the canonical type identity"
    );
    assert_eq!(alias_term.as_type_value(), Some(int32.type_id()));

    let checked_alias_type = checked
        .types()
        .project_type_term(*alias_term)
        .expect("a compile-time type value should refine to a checked type term");
    assert_eq!(checked_alias_type, int32);
    assert!(!checked_alias_type.contains_error());

    let embedded_term = checked_alias_type.as_compile_time_term();
    assert_eq!(
        checked
            .types()
            .project_type_term(embedded_term)
            .expect("an embedded checked type should project back into its narrow category"),
        checked_alias_type,
        "embedding a checked type into the wider category must preserve identity"
    );

    let function = first_ordinary_function(&checked);
    assert_eq!(function.parameters()[0].checked_type(), checked_alias_type);
    assert_eq!(function.return_type(), checked_alias_type);
    let return_expression = match &function.body().statements()[0] {
        lace_sema::HIRStatement::Return(statement) => statement.expression(),
        lace_sema::HIRStatement::ScrapReference(_) => {
            panic!("the source body should contain an ordinary return statement")
        }
        lace_sema::HIRStatement::Binding(_) => {
            panic!("the source body should not contain a local binding")
        }
        lace_sema::HIRStatement::Assignment(_) => {
            panic!("the source body should not contain a local assignment")
        }
        lace_sema::HIRStatement::Conditional(_) => {
            panic!("the source body should not contain a conditional statement")
        }
        lace_sema::HIRStatement::While(_) => {
            panic!("the source body should not contain a while statement")
        }
        lace_sema::HIRStatement::Expression(_) => {
            panic!("the source body should not contain an expression statement")
        }
    };
    assert_eq!(return_expression.checked_type(), checked_alias_type);
}

fn first_ordinary_function(program: &CheckedProgram) -> &HIRFunction {
    let Some(HIRDeclaration::Function(function)) = program.modules()[0].declarations().first()
    else {
        panic!("expected an ordinary function declaration");
    };

    function
}

#[test]
fn every_universe_is_classified_by_the_next_universe() {
    let module = parse_module("func main() -> Int32 { return 0 }\n");
    let checked = check_module(&module).expect("the program should check");

    for raw_level in [0, 1, 2, 17] {
        let level = UniverseLevel::new(raw_level);
        let successor_level = UniverseLevel::new(raw_level + 1);
        let universe = checked.types().universe(level);
        let successor = checked.types().universe(successor_level);

        assert_eq!(level.value(), raw_level);
        assert_eq!(
            checked.types().data(universe.type_id()),
            Some(TypeData::Universe(level))
        );
        assert_eq!(
            checked
                .types()
                .most_specific_type_of(universe)
                .expect("a valid universe should have a most-specific type"),
            successor
        );
        assert_eq!(
            checked.types().universe(level),
            universe,
            "asking for the same universe twice should preserve canonical identity"
        );
    }
}

#[test]
fn type_is_distinct_from_but_a_proper_true_subtype_of_universe_one() {
    let module = parse_module("func main() -> Int32 { return 0 }\n");
    let checked = check_module(&module).expect("the program should check");
    let type_classifier = builtin_type_named(&checked, "Type");
    let universe_one = checked.types().universe(UniverseLevel::new(1));

    assert_ne!(type_classifier, universe_one);
    let TrueSubtypeRelation::ProperSubtype(proper_witness) = checked
        .types()
        .classify_true_subtyping(type_classifier, universe_one)
        .expect("both terms belong to this checked program")
    else {
        panic!("Type should be a proper true subtype of Universe(1)");
    };
    assert_eq!(proper_witness.subtype(), type_classifier);
    assert_eq!(proper_witness.supertype(), universe_one);
    assert_eq!(
        checked
            .types()
            .classify_true_subtyping(universe_one, type_classifier)
            .expect("both terms belong to this checked program"),
        TrueSubtypeRelation::Unrelated
    );
    let TrueSubtypeRelation::Identity(identity_witness) = checked
        .types()
        .classify_true_subtyping(type_classifier, type_classifier)
        .expect("both terms belong to this checked program")
    else {
        panic!("a non-poisoned type should be identical to itself");
    };
    assert_eq!(identity_witness.type_term(), type_classifier);
}

#[test]
fn universe_successor_overflow_is_reported_instead_of_wrapping() {
    let module = parse_module("func main() -> Int32 { return 0 }\n");
    let checked = check_module(&module).expect("the program should check");
    let greatest_level = UniverseLevel::new(u32::MAX);

    let error = checked
        .types()
        .most_specific_type_of(checked.types().universe(greatest_level))
        .expect_err("the greatest finite level has no representable successor");
    let TypeStoreError::UniverseLevelOverflow(error) = error else {
        panic!("universe overflow should remain distinct from owner errors");
    };

    assert_eq!(error.level(), greatest_level);
}

#[test]
fn builtin_type_terms_have_their_specified_most_specific_types() {
    let module = parse_module("func main() -> Int32 { return 0 }\n");
    let checked = check_module(&module).expect("the program should check");
    let type_classifier = builtin_type_named(&checked, "Type");
    let int = builtin_type_named(&checked, "Int");
    let int32 = builtin_type_named(&checked, "Int32");

    assert_eq!(
        checked
            .types()
            .most_specific_type_of(int)
            .expect("Int should have a most-specific type"),
        type_classifier
    );
    assert_eq!(
        checked
            .types()
            .most_specific_type_of(int32)
            .expect("Int32 should have a most-specific type"),
        type_classifier
    );
    assert_eq!(
        checked
            .types()
            .most_specific_type_of(type_classifier)
            .expect("Type should have a most-specific type"),
        checked.types().universe(UniverseLevel::new(2))
    );
}

#[test]
fn poisoned_type_terms_preserve_their_category_without_fabricating_relations() {
    let module = parse_module("func main() -> Int32 { return 0 }\n");
    let checked = check_module(&module).expect("the program should check");
    let poison = checked.types().error();
    let int32 = checked.types().int32();

    assert!(poison.contains_error());
    assert_eq!(
        checked.types().data(poison.type_id()),
        Some(TypeData::Error)
    );

    let embedded_poison = poison.as_compile_time_term();
    assert!(embedded_poison.contains_error());
    assert!(embedded_poison.as_type_value().is_none());
    assert_eq!(
        embedded_poison.recovery_type(),
        Some(checked.types().type_classifier().type_id()),
        "type poison should retain Type as its contextual classifier"
    );
    assert_eq!(
        checked
            .types()
            .project_type_term(embedded_poison)
            .expect("poison should remain a valid checked type term"),
        poison,
        "poison should remain structurally valid across category boundaries"
    );
    assert_eq!(
        checked
            .types()
            .classify_true_subtyping(poison, int32)
            .expect("both terms belong to this checked program"),
        TrueSubtypeRelation::Poisoned
    );
    assert_eq!(
        checked
            .types()
            .classify_true_subtyping(int32, poison)
            .expect("both terms belong to this checked program"),
        TrueSubtypeRelation::Poisoned
    );
}

#[test]
fn an_unknown_return_type_does_not_cascade_into_a_return_mismatch() {
    let module = parse_module("func main() -> Missing { return 0 }\n");
    let error = check_module(&module).expect_err("the return type should be declared");
    let [diagnostic] = error.diagnostics() else {
        panic!("one unknown type should produce exactly one diagnostic");
    };

    assert_eq!(diagnostic.message(), "unknown type `Missing`");
}

#[test]
fn an_integer_literal_does_not_inhabit_the_type_classifier() {
    let module = parse_module("func impossible() -> Type { return 0 }\n");
    let error = check_module(&module).expect_err("an integer value is not itself a type");
    let [diagnostic] = error.diagnostics() else {
        panic!("one category mismatch should produce exactly one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "expected `Type`, found integer literal"
    );
}

fn builtin_type_named(program: &CheckedProgram, name: &str) -> CheckedTypeTerm {
    let declaration = unique_declaration_named(program, name);
    let content = program
        .declarations()
        .content(declaration.content())
        .expect("a builtin lookup should resolve to declaration content");
    let DeclContentKind::BuiltinType(builtin) = content.kind() else {
        panic!("`{name}` should be represented by builtin type content");
    };

    builtin.checked_type()
}

fn unique_declaration_named(program: &CheckedProgram, name: &str) -> lace_sema::DeclRef {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve to one declaration");
    };

    candidate.declaration()
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("type-system-contract.lace", text);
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
