//! Publication validation for nominal generic-LIR sum definitions.
//!
//! Generic lowering rehomes semantic enum and case identities. This validator
//! proves that the translated definition remains complete, owner-qualified,
//! and joined to its exact declaration and canonical nominal type. Each case's
//! payload retains exact slot identities and type terms. The separate runtime
//! inventory must be an ordered subset of complete source cases; this proves
//! availability without mistaking packed position for source identity.
//!
//! Case and slot source spans are validated independently because scrap
//! expansion may place them outside the enum declaration's source block.

use std::collections::HashSet;

use super::struct_definitions::{assert_aggregate_data_type_is_well_formed, AggregateTypeBoundary};
use crate::{
    GenericLIRBindingOrigin, GenericLIRCompileTimeTermKind, GenericLIRConcreteValue,
    GenericLIRDeclarationKind, GenericLIREnumDefinition, GenericLIRProgram,
};

/// Proves that every enum definition is a complete local nominal inventory.
pub(crate) fn assert_enum_definitions_are_well_formed(program: &GenericLIRProgram) {
    for definition in program.enum_definitions() {
        assert_definition_identity(program, definition);
        assert_complete_cases(program, definition);
        assert_runtime_possible_cases(definition);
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
    assert!(
        declaration.outer_content().is_none(),
        "enum declarations are not generic in this checkpoint",
    );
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
    let term = program
        .term(definition.type_().term())
        .expect("an enum's canonical type belongs to its program");
    assert!(
        matches!(
            term.kind(),
            GenericLIRCompileTimeTermKind::Concrete(
                GenericLIRConcreteValue::NominalEnumType(enumeration)
            ) if *enumeration == definition.id()
        ),
        "a direct enum definition retains its exact canonical nominal type",
    );
}

fn assert_complete_cases(program: &GenericLIRProgram, definition: &GenericLIREnumDefinition) {
    assert_eq!(
        definition.indexed_case_count,
        definition.cases().len(),
        "generic LIR retains every indexed enum case",
    );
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
            assert_aggregate_data_type_is_well_formed(
                program,
                slot.declared_type(),
                AggregateTypeBoundary::ClosedEnumPayload,
            );
        }
    }
}

/// Proves that runtime availability is one source-ordered case subset.
///
/// The vector deliberately does not carry or imply a dense tag. Its only
/// meaningful ordering is inherited from complete source case ordinals.
fn assert_runtime_possible_cases(definition: &GenericLIREnumDefinition) {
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
    use crate::GenericLIREnumCaseID;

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
