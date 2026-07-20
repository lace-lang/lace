//! Public contracts for normalization of Lace's compile-time language.
//!
//! These tests deliberately build semantic terms through public APIs rather
//! than through source infix syntax.  They specify the kernel that later
//! source checking will call after ordinary overload selection has resolved `+`
//! to the exact validated standard-add declaration. In particular,
//! normalization preserves declaration identity and operand order; it is not an
//! algebraic theorem prover.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, CompileTimeIntrinsic, CompileTimeNormalForm, CompileTimeNormalizationError,
    CompileTimeTerm, CompileTimeTermStore, CompileTimeTermStoreError, ConcreteRecovery,
    DefinitionalEquality, HIRDeclaration, HIRGenericDeclaration, NeutralCompileTimeTerm,
    TrueSubtypeRelation, UniverseLevel,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn concrete_integer_addition_normalizes_and_recovers_one_value() {
    let checked = check("func main() -> Int32 { return 0 }\n");
    let mut terms = CompileTimeTermStore::new();
    let three = int32_term(&checked, 3);
    let one = int32_term(&checked, 1);
    let four = int32_term(&checked, 4);
    let three_plus_one = terms
        .intrinsic_application(CompileTimeIntrinsic::IntegerAdd, [three, one])
        .expect("integer addition has two operands");
    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let empty = normalizer.empty_environment();

    let normal = normalizer
        .normalize(three_plus_one, &empty)
        .expect("small Int32 addition should normalize");
    let expected_value = checked.types().int32_value(4);

    assert_eq!(
        normal,
        CompileTimeNormalForm::Concrete(expected_value),
        "a reducible intrinsic application should not remain neutral"
    );
    assert_eq!(
        normalizer.recover_concrete(&normal),
        ConcreteRecovery::Concrete(expected_value),
        "normalization should cross the compile-time-to-concrete boundary explicitly"
    );
    assert_eq!(
        normalizer
            .definitionally_equal(three_plus_one, &empty, four, &empty)
            .expect("both terms should normalize"),
        DefinitionalEquality::Equal
    );
}

#[test]
fn neutral_integer_addition_reifies_without_algebraic_reordering() {
    let checked = check("func value<N: Int32>() -> Int32 { return N }\n");
    let value = generic_named(&checked, "value");
    let n = value.parameters()[0].declaration();
    let n_term = value.parameters()[0].term();
    let one = int32_term(&checked, 1);
    let mut terms = CompileTimeTermStore::new();
    let n_plus_one = terms
        .intrinsic_application(CompileTimeIntrinsic::IntegerAdd, [n_term, one])
        .expect("integer addition has two operands");
    let same_n_plus_one = terms
        .intrinsic_application(CompileTimeIntrinsic::IntegerAdd, [n_term, one])
        .expect("the same semantic application should remain constructible");
    let one_plus_n = terms
        .intrinsic_application(CompileTimeIntrinsic::IntegerAdd, [one, n_term])
        .expect("integer addition has two operands");
    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let empty = normalizer.empty_environment();

    let normal = normalizer
        .normalize(n_plus_one, &empty)
        .expect("a well-typed symbolic application should reify");
    let CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
        intrinsic,
        arguments,
    }) = &normal
    else {
        panic!("N + 1 should remain a neutral intrinsic application");
    };

    assert_eq!(*intrinsic, CompileTimeIntrinsic::IntegerAdd);
    assert_eq!(
        arguments.as_ref(),
        &[
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(n)),
            CompileTimeNormalForm::Concrete(checked.types().int32_value(1)),
        ],
        "reification must retain the source-independent semantic operand order"
    );
    assert_eq!(
        normalizer.recover_concrete(&normal),
        ConcreteRecovery::NonConcrete
    );
    assert_eq!(
        normalizer
            .definitionally_equal(n_plus_one, &empty, same_n_plus_one, &empty)
            .expect("both copies should normalize"),
        DefinitionalEquality::Equal
    );
    assert_eq!(
        normalizer
            .definitionally_equal(n_plus_one, &empty, one_plus_n, &empty)
            .expect("both operand orders should normalize"),
        DefinitionalEquality::Distinct,
        "definitional equality must not infer commutativity"
    );
}

#[test]
fn explicit_substitution_reduces_rigid_operands_by_declaration_identity() {
    let checked = check("func value<N: Int32>() -> Int32 { return N }\n");
    let value = generic_named(&checked, "value");
    let n = value.parameters()[0].declaration();
    let n_term = value.parameters()[0].term();
    let mut terms = CompileTimeTermStore::new();
    let n_plus_one = terms
        .intrinsic_application(
            CompileTimeIntrinsic::IntegerAdd,
            [n_term, int32_term(&checked, 1)],
        )
        .expect("integer addition has two operands");
    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let empty = normalizer.empty_environment();
    let three = normalizer
        .normalize(int32_term(&checked, 3), &empty)
        .expect("a concrete value is already normal");
    let substituted = empty.with_substitution(n, three);

    assert_eq!(
        normalizer
            .normalize(n_plus_one, &substituted)
            .expect("the substituted application should reduce"),
        CompileTimeNormalForm::Concrete(checked.types().int32_value(4))
    );
    assert_eq!(
        normalizer
            .definitionally_equal(n_plus_one, &substituted, int32_term(&checked, 4), &empty,)
            .expect("each side should normalize under its own environment"),
        DefinitionalEquality::Equal,
        "definitional equality must compare normalized results, not raw terms or environments"
    );
}

#[test]
fn substitution_values_are_recanonicalized_at_the_environment_boundary() {
    let checked = check("func value<N: Int32>() -> Int32 { return N }\n");
    let value = generic_named(&checked, "value");
    let n = value.parameters()[0].declaration();
    let n_term = value.parameters()[0].term();
    let terms = CompileTimeTermStore::new();
    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let empty = normalizer.empty_environment();
    let reducible_but_claimed_neutral =
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
            intrinsic: CompileTimeIntrinsic::IntegerAdd,
            arguments: Box::new([
                CompileTimeNormalForm::Concrete(checked.types().int32_value(3)),
                CompileTimeNormalForm::Concrete(checked.types().int32_value(1)),
            ]),
        });
    let substituted = empty.with_substitution(n, reducible_but_claimed_neutral);

    assert_eq!(
        normalizer
            .normalize(n_term, &substituted)
            .expect("public substitution values should be normalized before use"),
        CompileTimeNormalForm::Concrete(checked.types().int32_value(4)),
        "a public enum variant is representation, not proof that the value is canonical"
    );

    let malformed = empty.with_substitution(
        n,
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
            intrinsic: CompileTimeIntrinsic::IntegerAdd,
            arguments: Box::new([]),
        }),
    );
    assert!(matches!(
        normalizer
            .normalize(n_term, &malformed)
            .expect_err("forged normal syntax must still satisfy intrinsic shape contracts"),
        CompileTimeNormalizationError::WrongIntrinsicArity {
            intrinsic: CompileTimeIntrinsic::IntegerAdd,
            expected: 2,
            actual: 0,
        }
    ));
}

#[test]
fn same_spelled_parameters_from_distinct_binders_do_not_share_substitutions() {
    let checked = check(
        "func first<N: Int32>() -> Int32 { return N }\n\
         func second<N: Int32>() -> Int32 { return N }\n",
    );
    let first = generic_named(&checked, "first");
    let second = generic_named(&checked, "second");
    let first_n = first.parameters()[0].declaration();
    let second_n = second.parameters()[0].declaration();
    let terms = CompileTimeTermStore::new();
    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let empty = normalizer.empty_environment();
    let three = normalizer
        .normalize(int32_term(&checked, 3), &empty)
        .expect("a concrete value is already normal");
    let substitute_first_n = empty.with_substitution(first_n, three);

    assert_ne!(first_n, second_n);
    assert_eq!(
        normalizer
            .normalize(first.parameters()[0].term(), &substitute_first_n)
            .expect("the selected declaration should be substituted"),
        CompileTimeNormalForm::Concrete(checked.types().int32_value(3))
    );
    assert_eq!(
        normalizer
            .normalize(second.parameters()[0].term(), &substitute_first_n)
            .expect("an unrelated rigid declaration should remain neutral"),
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(second_n)),
        "substitution must never be keyed by the source spelling `N`"
    );
}

#[test]
fn substitution_reaches_intrinsic_children_of_a_symbolic_specialization() {
    let checked = check(
        "func target<N: Int32>() -> Int32 { return N }\n\
         func replacement<M: Int32>() -> Int32 { return M }\n",
    );
    let target = generic_named(&checked, "target");
    let replacement = generic_named(&checked, "replacement");
    let n = target.parameters()[0].declaration();
    let n_term = target.parameters()[0].term();
    let m = replacement.parameters()[0].declaration();
    let m_term = replacement.parameters()[0].term();
    let mut terms = CompileTimeTermStore::new();
    let n_plus_one = terms
        .intrinsic_application(
            CompileTimeIntrinsic::IntegerAdd,
            [n_term, int32_term(&checked, 1)],
        )
        .expect("integer addition has two operands");
    let specialization = terms
        .specialization(target.declaration(), [n_plus_one])
        .expect("the target generic has one compile-time argument");
    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let empty = normalizer.empty_environment();
    let rigid_m = normalizer
        .normalize(m_term, &empty)
        .expect("a rigid parameter should reify as a neutral value");
    let substitute_n_with_m = empty.with_substitution(n, rigid_m);

    let normal = normalizer
        .normalize(specialization, &substitute_n_with_m)
        .expect("substitution should traverse specialization arguments");
    let CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
        declaration,
        arguments,
    }) = &normal
    else {
        panic!("a specialization depending on M should remain neutral");
    };

    assert_eq!(*declaration, target.declaration());
    let [CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
        intrinsic,
        arguments: addition_arguments,
    })] = arguments.as_ref()
    else {
        panic!("the specialization argument should remain symbolic M + 1");
    };
    assert_eq!(*intrinsic, CompileTimeIntrinsic::IntegerAdd);
    assert_eq!(
        addition_arguments.as_ref(),
        &[
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(m)),
            CompileTimeNormalForm::Concrete(checked.types().int32_value(1)),
        ]
    );
    assert_eq!(
        normalizer.recover_concrete(&normal),
        ConcreteRecovery::NonConcrete,
        "this test intentionally does not classify an all-concrete specialization"
    );
}

#[test]
fn fully_concrete_specialization_reports_the_unimplemented_capability_boundary() {
    let checked = check("func target<N: Int32>() -> Int32 { return N }\n");
    let target = generic_named(&checked, "target");
    let mut terms = CompileTimeTermStore::new();
    let concrete_specialization = terms
        .specialization(target.declaration(), [int32_term(&checked, 3)])
        .expect("the target generic has one compile-time argument");
    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let empty = normalizer.empty_environment();

    assert_eq!(
        normalizer
            .normalize(concrete_specialization, &empty)
            .expect_err("the kernel cannot yet construct concrete specialized values"),
        CompileTimeNormalizationError::ConcreteSpecializationUnsupported {
            declaration: target.declaration(),
        },
        "an all-concrete specialization must not masquerade as a neutral term"
    );
}

#[test]
fn concrete_recovery_distinguishes_neutral_knowledge_from_poison() {
    let checked = check("func value<N: Int32>() -> Int32 { return N }\n");
    let value = generic_named(&checked, "value");
    let n_term = value.parameters()[0].term();
    let terms = CompileTimeTermStore::new();
    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let empty = normalizer.empty_environment();
    let neutral = normalizer
        .normalize(n_term, &empty)
        .expect("a rigid parameter should reify");
    let poison = normalizer
        .normalize(CompileTimeTerm::error(checked.types().int32()), &empty)
        .expect("pre-existing poison is a normal recovery outcome");

    assert_eq!(
        normalizer.recover_concrete(&neutral),
        ConcreteRecovery::NonConcrete
    );
    assert!(matches!(poison, CompileTimeNormalForm::Poisoned { .. }));
    assert_eq!(
        normalizer.recover_concrete(&poison),
        ConcreteRecovery::Poisoned,
        "poison is not merely an unresolved but otherwise valid term"
    );
}

#[test]
fn malformed_intrinsic_arity_is_rejected_at_term_construction() {
    let checked = check("func main() -> Int32 { return 0 }\n");
    let mut terms = CompileTimeTermStore::new();

    let error = terms
        .intrinsic_application(CompileTimeIntrinsic::IntegerAdd, [int32_term(&checked, 1)])
        .expect_err("integer addition requires exactly two operands");

    assert_eq!(
        error,
        CompileTimeTermStoreError::WrongIntrinsicArity {
            intrinsic: CompileTimeIntrinsic::IntegerAdd,
            expected: 2,
            actual: 1,
        }
    );
}

#[test]
fn a_non_integer_intrinsic_operand_returns_a_structured_kernel_error() {
    let checked = check("func main() -> Int32 { return 0 }\n");
    let mut terms = CompileTimeTermStore::new();
    let type_value = checked.types().type_classifier().as_compile_time_term();
    let malformed = terms
        .intrinsic_application(
            CompileTimeIntrinsic::IntegerAdd,
            [type_value, int32_term(&checked, 1)],
        )
        .expect("arity is a term-shape property; operand meaning is checked by normalization");
    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let empty = normalizer.empty_environment();

    let error = normalizer
        .normalize(malformed, &empty)
        .expect_err("a type value is not an integer operand");

    assert!(matches!(
        error,
        CompileTimeNormalizationError::WrongIntrinsicOperand {
            intrinsic: CompileTimeIntrinsic::IntegerAdd,
            operand_index: 0,
            ..
        }
    ));
}

#[test]
fn a_type_valued_rigid_parameter_is_not_a_symbolic_integer_operand() {
    let checked = check("func type_value<T: Type>() -> Type { return T }\n");
    let type_value = generic_named(&checked, "type_value");
    let mut terms = CompileTimeTermStore::new();
    let malformed = terms
        .intrinsic_application(
            CompileTimeIntrinsic::IntegerAdd,
            [type_value.parameters()[0].term(), int32_term(&checked, 1)],
        )
        .expect("arity is valid even though the first operand has type Type");
    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let empty = normalizer.empty_environment();

    assert!(matches!(
        normalizer
            .normalize(malformed, &empty)
            .expect_err("symbolic operands retain their checked declared types"),
        CompileTimeNormalizationError::WrongIntrinsicOperand {
            intrinsic: CompileTimeIntrinsic::IntegerAdd,
            operand_index: 0,
            ..
        }
    ));
}

#[test]
fn normalization_rejects_handles_owned_by_other_programs_and_term_stores() {
    let first = check("func value<N: Int32>() -> Int32 { return N }\n");
    let second = check("func value<N: Int32>() -> Int32 { return N }\n");
    let first_value = generic_named(&first, "value");
    let second_value = generic_named(&second, "value");
    let mut first_terms = CompileTimeTermStore::new();
    let foreign_compound = first_terms
        .intrinsic_application(
            CompileTimeIntrinsic::IntegerAdd,
            [int32_term(&first, 1), int32_term(&first, 2)],
        )
        .expect("integer addition has two operands");
    let second_terms = CompileTimeTermStore::new();
    let first_normalizer = first.compile_time_normalizer_with_terms(&second_terms);
    let first_empty = first_normalizer.empty_environment();
    let second_normalizer = second.compile_time_normalizer_with_terms(&second_terms);
    let second_empty = second_normalizer.empty_environment();

    assert!(matches!(
        first_normalizer
            .normalize(int32_term(&second, 1), &first_empty)
            .expect_err("concrete values retain their program-owned type identity"),
        CompileTimeNormalizationError::ForeignType { .. }
    ));
    assert!(matches!(
        first_normalizer
            .normalize(second_value.parameters()[0].term(), &first_empty)
            .expect_err("rigid terms retain their declaration owner"),
        CompileTimeNormalizationError::ForeignDeclaration { .. }
    ));
    assert!(matches!(
        first_normalizer
            .normalize(first_value.parameters()[0].term(), &second_empty)
            .expect_err("normalization environments retain their declaration owner"),
        CompileTimeNormalizationError::ForeignEnvironment { .. }
    ));
    assert!(matches!(
        first_normalizer
            .normalize(foreign_compound, &first_empty)
            .expect_err("compound handles resolve only through their originating term store"),
        CompileTimeNormalizationError::CompoundTermFromAnotherStore { .. }
    ));
}

#[test]
fn checked_integer_overflow_is_reported_without_wrapping() {
    let checked = check("func main() -> Int32 { return 0 }\n");
    let mut terms = CompileTimeTermStore::new();
    let overflowing = terms
        .intrinsic_application(
            CompileTimeIntrinsic::IntegerAdd,
            [int32_term(&checked, i32::MAX), int32_term(&checked, 1)],
        )
        .expect("integer addition has two operands");
    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let empty = normalizer.empty_environment();

    let error = normalizer
        .normalize(overflowing, &empty)
        .expect_err("Int32::MAX + 1 is not representable as Int32");

    assert!(matches!(
        error,
        CompileTimeNormalizationError::IntegerOverflow {
            intrinsic: CompileTimeIntrinsic::IntegerAdd,
            ..
        }
    ));
}

#[test]
fn poisoned_intrinsic_operands_propagate_without_cascading_errors() {
    let checked = check("func main() -> Int32 { return 0 }\n");
    let mut terms = CompileTimeTermStore::new();
    let poison = CompileTimeTerm::error(checked.types().int32());
    let otherwise_invalid_type_operand = checked.types().type_classifier().as_compile_time_term();
    let inner = terms
        .intrinsic_application(
            CompileTimeIntrinsic::IntegerAdd,
            [poison, otherwise_invalid_type_operand],
        )
        .expect("the application has the correct arity");
    let outer = terms
        .intrinsic_application(
            CompileTimeIntrinsic::IntegerAdd,
            [inner, otherwise_invalid_type_operand],
        )
        .expect("the application has the correct arity");
    let reversed = terms
        .intrinsic_application(
            CompileTimeIntrinsic::IntegerAdd,
            [otherwise_invalid_type_operand, poison],
        )
        .expect("the application has the correct arity");
    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let empty = normalizer.empty_environment();

    let inner_normal = normalizer
        .normalize(inner, &empty)
        .expect("poison should suppress a secondary operand error");
    let outer_normal = normalizer
        .normalize(outer, &empty)
        .expect("nested poison should suppress another secondary operand error");
    let reversed_normal = normalizer
        .normalize(reversed, &empty)
        .expect("poison should suppress an earlier operand-category cascade too");

    assert!(matches!(
        inner_normal,
        CompileTimeNormalForm::Poisoned { .. }
    ));
    assert!(matches!(
        outer_normal,
        CompileTimeNormalForm::Poisoned { .. }
    ));
    assert!(matches!(
        reversed_normal,
        CompileTimeNormalForm::Poisoned { .. }
    ));
    assert_eq!(
        normalizer
            .definitionally_equal(inner, &empty, outer, &empty)
            .expect("poison is a classified equality outcome, not another failure"),
        DefinitionalEquality::Poisoned
    );
    assert_eq!(
        normalizer
            .definitionally_equal(poison, &empty, otherwise_invalid_type_operand, &empty,)
            .expect("a poisoned left term should suppress unrelated right-side checking"),
        DefinitionalEquality::Poisoned
    );
}

#[test]
fn definitional_equality_remains_distinct_from_true_subtyping() {
    let checked = check("func main() -> Int32 { return 0 }\n");
    let terms = CompileTimeTermStore::new();
    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let empty = normalizer.empty_environment();
    let type_classifier = checked.types().type_classifier();
    let universe_one = checked.types().universe(UniverseLevel::new(1));

    assert_eq!(
        normalizer
            .definitionally_equal(
                type_classifier.as_compile_time_term(),
                &empty,
                universe_one.as_compile_time_term(),
                &empty,
            )
            .expect("both type values should normalize"),
        DefinitionalEquality::Distinct
    );
    assert_eq!(
        normalizer
            .definitionally_equal(
                type_classifier.as_compile_time_term(),
                &empty,
                type_classifier.as_compile_time_term(),
                &empty,
            )
            .expect("a concrete type value should equal itself"),
        DefinitionalEquality::Equal
    );
    assert!(matches!(
        checked
            .types()
            .classify_true_subtyping(type_classifier, universe_one)
            .expect("both types belong to this checked program"),
        TrueSubtypeRelation::ProperSubtype(_)
    ));
}

fn int32_term(program: &lace_sema::CheckedProgram, value: i32) -> CompileTimeTerm {
    CompileTimeTerm::Concrete(program.types().int32_value(value))
}

fn generic_named<'program>(
    program: &'program lace_sema::CheckedProgram,
    name: &str,
) -> &'program HIRGenericDeclaration {
    program.modules()[0]
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic) if generic.name() == name => Some(generic),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected a generic declaration named `{name}`"))
}

fn check(text: &str) -> lace_sema::CheckedProgram {
    let module = parse_module(text);
    check_module(&module).expect("the normalization fixture should check")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("compile-time-normalization-contract.lace", text);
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
