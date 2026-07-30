//! Publication validation for nominal generic-LIR sum definitions.
//!
//! Generic lowering rehomes semantic enum and case identities. This validator
//! proves that the translated definition remains complete, owner-qualified,
//! and joined to its exact declaration and canonical nominal type. A direct
//! enum stores that nominal type directly. A parametric enum instead stores the
//! application of its one enclosing Generic telescope to the same rigid binders
//! in declaration order. Its case payloads retain those rigid terms, so one
//! source case inventory can describe every later exact application.
//!
//! The template's runtime-case inventory is deliberately conservative. A
//! generic definition retains every source case because a rigid binder cannot
//! justify application-specific pruning. Exact value occurrences carry their
//! applied type separately; CFG validation uses that type when it authenticates
//! construction and switch behavior. Direct definitions retain the
//! source-ordered subset already proved by semantic inhabitation analysis.
//!
//! Case and slot source spans are validated independently because scrap
//! expansion may place them outside the enum declaration's source block.

use std::collections::HashSet;

use super::struct_definitions::{
    assert_aggregate_data_type_is_well_formed, assert_applied_nominal_type, AggregateTypeBoundary,
    NominalTemplateSource,
};
use crate::{
    GenericLIRBindingOrigin, GenericLIRCompileTimeTermKind, GenericLIRConcreteValue,
    GenericLIRDeclarationKind, GenericLIREnumDefinition, GenericLIRProgram,
};

/// Proves that every enum definition is a complete local nominal inventory.
pub(crate) fn assert_enum_definitions_are_well_formed(program: &GenericLIRProgram) {
    for definition in program.enum_definitions() {
        assert_definition_identity(program, definition);
        assert_complete_cases(program, definition);
        assert_runtime_possible_cases(program, definition);
    }
}

fn assert_definition_identity(program: &GenericLIRProgram, definition: &GenericLIREnumDefinition) {
    let declaration = program
        .declaration(definition.declaration())
        .expect("enum declarations belong to their generic LIR program");
    assert_eq!(
        declaration.kind(),
        GenericLIRDeclarationKind::Enum(definition.id()),
        "an enum definition's declaration resolves back to its nominal identity",
    );
    assert_definition_declaration_chain(program, definition, declaration);
    let binding = program
        .binding(declaration.binding())
        .expect("enum bindings belong to their generic LIR program");
    assert_eq!(
        binding.name().written_span(),
        Some(definition.name_span()),
        "an enum definition retains its binding's exact written name",
    );
    match binding.origin() {
        GenericLIRBindingOrigin::PrimarySource { declaration_span } => {
            assert_eq!(declaration_span, definition.source_span());
            assert!(
                program
                    .modules()
                    .iter()
                    .any(|module| module.enums().contains(&definition.id())),
                "every primary-source enum belongs to the presented module",
            );
        }
        GenericLIRBindingOrigin::Prelude { declaration_span }
        | GenericLIRBindingOrigin::Environment {
            declaration_span, ..
        } => {
            assert_eq!(declaration_span, definition.source_span());
            assert!(
                program
                    .modules()
                    .iter()
                    .all(|module| !module.enums().contains(&definition.id())),
                "dependency enums remain outside primary presentation membership",
            );
        }
        GenericLIRBindingOrigin::Synthesized { .. } | GenericLIRBindingOrigin::Kernel { .. } => {
            panic!("nominal enum definitions originate in source modules")
        }
    }
    assert_contains_span(
        definition.source_span(),
        definition.name_span(),
        "an enum declaration span contains its written name",
    );
    assert_definition_type(program, definition, declaration.outer_content());
}

/// Proves that a source enum is direct or wrapped by exactly one Generic layer.
fn assert_definition_declaration_chain(
    program: &GenericLIRProgram,
    definition: &GenericLIREnumDefinition,
    declaration: &crate::GenericLIRDeclaration,
) {
    let Some(outer_id) = declaration.outer_content() else {
        return;
    };
    let outer = program
        .declaration(outer_id)
        .expect("a generic enum's enclosing declaration belongs to its program");
    let GenericLIRDeclarationKind::Generic(generic_id) = outer.kind() else {
        panic!("an enum definition's enclosing declaration is Generic")
    };
    let generic = program
        .generic(generic_id)
        .expect("a generic enum's enclosing telescope belongs to its program");
    assert_eq!(
        generic.declaration(),
        outer.id(),
        "a generic enum's telescope resolves through its enclosing declaration",
    );
    assert_eq!(
        generic.inner_declaration(),
        definition.declaration(),
        "a generic enum's telescope wraps its exact inner Enum layer",
    );
}

/// Proves the canonical type term for a direct definition or rigid template.
fn assert_definition_type(
    program: &GenericLIRProgram,
    definition: &GenericLIREnumDefinition,
    outer_content: Option<crate::GenericLIRDeclarationID>,
) {
    let term = program
        .term(definition.type_().term())
        .expect("an enum's canonical type belongs to its program");
    let Some(generic_declaration) = outer_content else {
        assert!(
            matches!(
                term.kind(),
                GenericLIRCompileTimeTermKind::Concrete(
                    GenericLIRConcreteValue::NominalEnumType(enumeration)
                ) if *enumeration == definition.id()
            ),
            "a direct enum definition retains its exact canonical nominal type",
        );
        return;
    };

    assert_applied_nominal_type(
        program,
        definition.type_(),
        NominalTemplateSource::Enum(definition.id()),
    );
    let GenericLIRCompileTimeTermKind::Specialization {
        declaration,
        arguments,
    } = term.kind()
    else {
        unreachable!("nominal application authentication established a specialization")
    };
    assert_eq!(
        declaration.declaration(),
        generic_declaration,
        "a generic enum template applies its exact enclosing Generic layer",
    );
    let outer = program
        .declaration(generic_declaration)
        .expect("a generic enum's enclosing declaration resolves");
    let GenericLIRDeclarationKind::Generic(generic_id) = outer.kind() else {
        unreachable!("the declaration-chain proof established a Generic layer")
    };
    let generic = program
        .generic(generic_id)
        .expect("a generic enum's telescope resolves");
    assert_eq!(
        arguments.len(),
        generic.binders().len(),
        "a generic enum template supplies one rigid argument per binder",
    );
    for (argument, binder) in arguments.iter().zip(generic.binders()) {
        let argument = program
            .term(*argument)
            .expect("a generic enum template argument belongs to its program");
        assert!(
            matches!(
                argument.kind(),
                GenericLIRCompileTimeTermKind::Binder(reference)
                    if reference.binder() == *binder
            ),
            "a generic enum template applies each rigid binder to itself in declaration order",
        );
    }
}

fn assert_complete_cases(program: &GenericLIRProgram, definition: &GenericLIREnumDefinition) {
    assert_eq!(
        definition.indexed_case_count,
        definition.cases().len(),
        "generic LIR retains every indexed enum case",
    );
    let declaration = program
        .declaration(definition.declaration())
        .expect("an enum definition's declaration belongs to its program");
    let boundary = if declaration.outer_content().is_some() {
        AggregateTypeBoundary::ParametricEnumTemplate
    } else {
        AggregateTypeBoundary::ClosedEnumPayload
    };
    let mut names = HashSet::new();
    for (ordinal, case) in definition.cases().iter().enumerate() {
        assert_eq!(
            case.id().enumeration(),
            definition.id(),
            "every case retains its exact nominal owner",
        );
        assert_eq!(
            case.id().ordinal(),
            ordinal,
            "every case retains flattened semantic declaration order",
        );
        assert!(!case.name().is_empty(), "enum case names are nonempty");
        assert!(
            names.insert(case.name()),
            "case names are unique within one enum",
        );
        assert_contains_span(
            case.source_span(),
            case.name_span(),
            "a case declaration span contains its written name",
        );
        for (slot_ordinal, slot) in case.payload().iter().enumerate() {
            assert_eq!(
                slot.id().case(),
                case.id(),
                "every enum payload slot belongs to its enclosing case",
            );
            assert_eq!(
                slot.id().ordinal(),
                slot_ordinal,
                "enum payload slots preserve exact declaration order",
            );
            if let Some(label) = slot.external_label() {
                assert!(!label.is_empty(), "an external payload label is nonempty");
            }
            assert_contains_span(
                case.source_span(),
                slot.declaration_evidence_span(),
                "a case declaration span contains each payload slot",
            );
            assert_contains_span(
                case.source_span(),
                slot.type_expression_span(),
                "a case declaration span contains each payload type expression",
            );
            assert_aggregate_data_type_is_well_formed(program, slot.declared_type(), boundary);
        }
    }
}

/// Proves that runtime availability is one source-ordered case subset.
///
/// The vector deliberately does not carry or imply a dense tag. Its only
/// meaningful ordering is inherited from complete source case ordinals.
fn assert_runtime_possible_cases(
    program: &GenericLIRProgram,
    definition: &GenericLIREnumDefinition,
) {
    let mut previous_ordinal = None;
    let mut seen = HashSet::new();
    for case in definition.runtime_possible_cases() {
        definition
            .case(*case)
            .expect("a runtime-possible case belongs to its complete source definition");
        assert!(
            seen.insert(*case),
            "a runtime-possible case appears exactly once",
        );
        assert!(
            previous_ordinal.is_none_or(|previous| previous < case.ordinal()),
            "runtime-possible cases preserve source declaration order",
        );
        previous_ordinal = Some(case.ordinal());
    }

    let declaration = program
        .declaration(definition.declaration())
        .expect("an enum definition's declaration belongs to its program");
    if declaration.outer_content().is_some() {
        assert_eq!(
            definition.runtime_possible_cases().len(),
            definition.cases().len(),
            "a generic enum template conservatively retains every source case",
        );
    }
}

fn assert_contains_span(outer: lace_source::Span, inner: lace_source::Span, message: &str) {
    assert!(
        outer.source_id() == inner.source_id()
            && outer.start() <= inner.start()
            && inner.end() <= outer.end(),
        "{message}",
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{GenericLIRCompileTimeTermType, GenericLIREnumCaseID};

    #[test]
    #[should_panic(expected = "generic LIR retains every indexed enum case")]
    fn publication_rejects_a_lowering_dropped_case_suffix() {
        let mut program = lower("enum Direction { case North; case South }\n");
        let mut definition = program.enum_definitions()[0].clone();
        definition.cases.pop();
        program.replace_test_enum_definition(definition);

        assert_enum_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(expected = "every case retains its exact nominal owner")]
    fn publication_rejects_a_case_owned_by_an_equal_shaped_enum() {
        let mut program = lower(
            "enum Left { case Same }\n\
             enum Right { case Same }\n",
        );
        let mut left = program.enum_definitions()[0].clone();
        let right = program.enum_definitions()[1].id();
        left.cases[0].id = GenericLIREnumCaseID::new(right, 0);
        program.replace_test_enum_definition(left);

        assert_enum_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(expected = "every case retains flattened semantic declaration order")]
    fn publication_rejects_a_case_with_the_wrong_owner_local_ordinal() {
        let mut program = lower("enum Direction { case North }\n");
        let mut definition = program.enum_definitions()[0].clone();
        definition.cases[0].id = GenericLIREnumCaseID::new(definition.id(), 1);
        program.replace_test_enum_definition(definition);

        assert_enum_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(expected = "an enum definition's declaration resolves back")]
    fn publication_rejects_a_definition_connected_to_another_enum_declaration() {
        let mut program = lower(
            "enum Left { case Same }\n\
             enum Right { case Same }\n",
        );
        let mut left = program.enum_definitions()[0].clone();
        left.declaration = program.enum_definitions()[1].declaration();
        program.replace_test_enum_definition(left);

        assert_enum_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(expected = "a direct enum definition retains its exact canonical nominal type")]
    fn publication_rejects_a_definition_with_another_enums_type_term() {
        let mut program = lower(
            "enum Left { case Same }\n\
             enum Right { case Same }\n",
        );
        let mut left = program.enum_definitions()[0].clone();
        left.type_ = program.enum_definitions()[1].type_();
        program.replace_test_enum_definition(left);

        assert_enum_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(
        expected = "an applied nominal type targets the wrapper of its exact source definition"
    )]
    fn publication_rejects_a_generic_enum_using_another_enums_wrapper() {
        let mut program = lower(
            "enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
             enum Either<Left, Right> { case First(Left); case Second(Right) }\n",
        );
        let mut result = enum_named(&program, "Result").clone();
        result.type_ = enum_named(&program, "Either").type_();
        program.replace_test_enum_definition(result);

        assert_enum_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(
        expected = "a generic enum template applies each rigid binder to itself in declaration order"
    )]
    fn publication_rejects_swapped_rigid_template_binders() {
        let mut program = lower(generic_enum_fixture());
        let result = enum_named(&program, "Result");
        let mut term = program
            .term(result.type_().term())
            .expect("the Result template type should resolve")
            .clone();
        let GenericLIRCompileTimeTermKind::Specialization { arguments, .. } = &mut term.kind else {
            panic!("the Result template should be a generic application")
        };
        arguments.swap(0, 1);
        program.replace_test_term(term);

        assert_enum_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(
        expected = "a generic enum template applies each rigid binder to itself in declaration order"
    )]
    fn publication_rejects_a_foreign_rigid_template_binder() {
        let mut program = lower(
            "enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
             enum Box<Element> { case Present(Element) }\n",
        );
        let result = enum_named(&program, "Result");
        let foreign_binder = enum_named(&program, "Box").cases()[0].payload()[0]
            .declared_type()
            .term();
        let mut term = program
            .term(result.type_().term())
            .expect("the Result template type should resolve")
            .clone();
        let GenericLIRCompileTimeTermKind::Specialization { arguments, .. } = &mut term.kind else {
            panic!("the Result template should be a generic application")
        };
        arguments[0] = foreign_binder;
        program.replace_test_term(term);

        assert_enum_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(expected = "an applied nominal type supplies one argument per template binder")]
    fn publication_rejects_a_generic_enum_template_with_wrong_arity() {
        let mut program = lower(generic_enum_fixture());
        let result = enum_named(&program, "Result");
        let mut term = program
            .term(result.type_().term())
            .expect("the Result template type should resolve")
            .clone();
        let GenericLIRCompileTimeTermKind::Specialization { arguments, .. } = &mut term.kind else {
            panic!("the Result template should be a generic application")
        };
        arguments.pop();
        program.replace_test_term(term);

        assert_enum_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(
        expected = "an applied nominal argument has its binder's instantiated classifier"
    )]
    fn publication_rejects_a_generic_enum_binder_with_wrong_classifier() {
        let mut program = lower(generic_enum_fixture());
        let result = enum_named(&program, "Result");
        let result_type = program
            .term(result.type_().term())
            .expect("the Result template type should resolve");
        let GenericLIRCompileTimeTermKind::Specialization { arguments, .. } = result_type.kind()
        else {
            panic!("the Result template should be a generic application")
        };
        let mut binder_term = program
            .term(arguments[0])
            .expect("the Result template should apply its first binder")
            .clone();
        binder_term.type_descriptor = GenericLIRCompileTimeTermType::UniverseSuccessor(0);
        program.replace_test_term(binder_term);

        assert_enum_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(
        expected = "an applied nominal type targets the wrapper of its exact source definition"
    )]
    fn publication_rejects_a_struct_wrapper_as_a_generic_enum_template() {
        let mut program = lower(
            "enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
             struct Pair<First, Second> { let first: First; let second: Second }\n",
        );
        let mut result = enum_named(&program, "Result").clone();
        result.type_ = program.struct_definitions()[0].type_();
        program.replace_test_enum_definition(result);

        assert_enum_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(expected = "a closed aggregate data type contains no unresolved generic binder")]
    fn publication_rejects_a_rigid_binder_in_a_direct_enum_payload() {
        let mut program = lower(
            "enum Box<Value> { case Present(Value) }\n\
             enum Direct { case Present(Int32) }\n",
        );
        let binder_type = enum_named(&program, "Box").cases()[0].payload()[0].declared_type();
        let mut direct = enum_named(&program, "Direct").clone();
        direct.cases[0].payload[0].declared_type = binder_type;
        program.replace_test_enum_definition(direct);

        assert_enum_definitions_are_well_formed(&program);
    }

    fn generic_enum_fixture() -> &'static str {
        "enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n"
    }

    fn enum_named<'program>(
        program: &'program GenericLIRProgram,
        name: &str,
    ) -> &'program GenericLIREnumDefinition {
        program
            .enum_definitions()
            .iter()
            .find(|definition| {
                let declaration = program
                    .declaration(definition.declaration())
                    .expect("a fixture enum declaration should resolve");
                program
                    .binding(declaration.binding())
                    .expect("a fixture enum binding should resolve")
                    .name()
                    .text()
                    == Some(name)
            })
            .unwrap_or_else(|| panic!("expected enum `{name}`"))
    }

    fn lower(text: &str) -> GenericLIRProgram {
        let fixture = crate::semantic_test_support::StandardKernelModule::parse(
            "generic-enum-validation.lace",
            text,
        );
        let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
            .expect("the generic enum validation fixture should pass semantic checking");

        crate::lower_checked_program(&checked)
            .expect("the unmodified payload-free enum fixture should lower")
    }
}
