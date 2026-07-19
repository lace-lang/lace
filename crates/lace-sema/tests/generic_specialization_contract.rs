//! Public contracts for typed declaration specialization.
//!
//! Generic application syntax is preserved by the parser, but source
//! elaboration of that syntax remains a later capability. These tests exercise
//! the semantic operation that source checking will call: normalize typed
//! compile-time arguments, append one canonical substitution frame, and return
//! the generic declaration's wrapped content under that environment.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, CompileTimeIntrinsic, CompileTimeNormalForm,
    CompileTimeNormalizationError, CompileTimeTerm, CompileTimeTermStore, DeclRef,
    GenericSpecializationError, HIRDeclaration, HIRGenericDeclaration, NeutralCompileTimeTerm,
    SpecializationArgument,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn mixed_type_and_value_arguments_specialize_one_dependent_telescope() {
    let mut checked = check("func choose<T: Type, V: T>(value: T) -> T { return value }\n");
    let (choose, parameters, inner_content) = generic_parts(&checked, "choose");
    let [type_parameter, value_parameter] = parameters.as_slice() else {
        panic!("choose should retain its two-parameter telescope");
    };
    let terms = CompileTimeTermStore::new();
    let int32_type = checked.types().int32();
    let int32_type_term = int32_type.as_compile_time_term();
    let four = int32_term(&checked, 4);

    let specialized = checked
        .specialize_generic(
            &terms,
            choose,
            [
                SpecializationArgument::CompileTime(int32_type_term),
                SpecializationArgument::CompileTime(four),
            ],
        )
        .expect("T = Int32 should make the later V: T argument accept 4");

    assert_eq!(specialized.content(), inner_content);
    let environment = checked
        .declarations()
        .substitution_environment(specialized.substitutions())
        .expect("the specialized reference should retain its argument frame");
    assert_eq!(environment.parent(), Some(choose.substitutions()));
    assert_eq!(environment.generic(), Some(choose));
    assert_eq!(
        environment.arguments(),
        &[
            CompileTimeNormalForm::Concrete(type_value(int32_type)),
            CompileTimeNormalForm::Concrete(checked.types().int32_value(4)),
        ],
        "type- and value-valued arguments should inhabit one frame representation"
    );

    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let specialized_environment = normalizer
        .environment_for(specialized.substitutions())
        .expect("the canonical frame should be usable for normalization");
    assert_eq!(
        normalizer
            .normalize(type_parameter.term, &specialized_environment)
            .expect("T should substitute to Int32"),
        CompileTimeNormalForm::Concrete(type_value(int32_type))
    );
    assert_eq!(
        normalizer
            .normalize(value_parameter.term, &specialized_environment)
            .expect("V should substitute to the concrete value 4"),
        CompileTimeNormalForm::Concrete(checked.types().int32_value(4))
    );
}

#[test]
fn nested_specialization_contexts_retain_every_binder_layer() {
    let mut checked = check(
        "func Foo<T: Type>(value: T) -> T { return value }\n\
         func Bar<N: Int32>() -> Int32 { return N }\n\
         func someFunc() -> Int32 { return 0 }\n\
         func Other<T: Type>(value: T) -> T { return value }\n",
    );
    let (foo, foo_parameters, foo_inner_content) = generic_parts(&checked, "Foo");
    let (bar, bar_parameters, bar_inner_content) = generic_parts(&checked, "Bar");
    let (_other, other_parameters, _) = generic_parts(&checked, "Other");
    let some_func = ordinary_declaration_named(&checked, "someFunc");
    let terms = CompileTimeTermStore::new();
    let int32_type = checked.types().int32();
    let int32_type_term = int32_type.as_compile_time_term();
    let four = int32_term(&checked, 4);

    let specialized_foo = checked
        .specialize_generic(
            &terms,
            foo,
            [SpecializationArgument::CompileTime(int32_type_term)],
        )
        .expect("Foo<Int32> should specialize");
    let foo_environment = specialized_foo.substitutions();
    let bar_under_foo = checked
        .declarations()
        .select_content_under_substitutions(bar.content(), foo_environment)
        .expect("future member lookup should be able to retain an outer environment");
    let contextual_bar_parameter = checked
        .declarations()
        .select_content_under_substitutions(
            bar_parameters[0].declaration.content(),
            foo_environment,
        )
        .expect("Bar.N should share Bar's inherited outer context");
    let specialized_bar = checked
        .specialize_generic(
            &terms,
            bar_under_foo,
            [SpecializationArgument::CompileTime(four)],
        )
        .expect("Bar<4> should append a frame beneath Foo<Int32>");
    let bar_environment = specialized_bar.substitutions();
    let final_reference = checked
        .declarations()
        .select_content_under_substitutions(some_func.content(), bar_environment)
        .expect("the already-selected someFunc content should retain both frames");

    assert_eq!(specialized_foo.content(), foo_inner_content);
    assert_eq!(specialized_bar.content(), bar_inner_content);
    assert_eq!(final_reference.content(), some_func.content());
    assert_eq!(final_reference.substitutions(), bar_environment);

    let foo_frame = checked
        .declarations()
        .substitution_environment(foo_environment)
        .expect("Foo<Int32> should own one frame");
    assert_eq!(foo_frame.parent(), Some(foo.substitutions()));
    assert_eq!(foo_frame.generic(), Some(foo));
    assert_eq!(
        foo_frame.arguments(),
        &[CompileTimeNormalForm::Concrete(type_value(int32_type))]
    );

    let bar_frame = checked
        .declarations()
        .substitution_environment(bar_environment)
        .expect("Bar<4> should own one frame");
    assert_eq!(bar_frame.parent(), Some(foo_environment));
    assert_eq!(bar_frame.generic(), Some(bar_under_foo));
    assert_eq!(
        bar_frame.arguments(),
        &[CompileTimeNormalForm::Concrete(
            checked.types().int32_value(4)
        )]
    );

    let empty = checked
        .declarations()
        .substitution_environment(foo.substitutions())
        .expect("the unspecialized Foo reference should use the root environment");
    assert!(empty.is_empty());
    assert_eq!(empty.parent(), None);
    assert_eq!(empty.generic(), None);
    assert!(empty.arguments().is_empty());

    assert_eq!(
        checked
            .declarations()
            .content(foo_inner_content)
            .expect("Foo's inner content should resolve")
            .outer_content(),
        Some(foo.content()),
        "outer_content should describe Foo's own generic wrapper only"
    );
    assert_eq!(
        checked
            .declarations()
            .content(bar_inner_content)
            .expect("Bar's inner content should resolve")
            .outer_content(),
        Some(bar.content()),
        "Bar's wrapper relation must not be rewritten as containment under Foo"
    );
    assert_eq!(
        checked
            .declarations()
            .content(some_func.content())
            .expect("someFunc content should resolve")
            .outer_content(),
        None,
        "the focused context API must not fabricate lexical namespace containment"
    );

    let normalizer = checked.compile_time_normalizer_with_terms(&terms);
    let final_environment = normalizer
        .environment_for(final_reference.substitutions())
        .expect("the final reference should expose both substitution frames");
    assert_eq!(
        normalizer
            .normalize(foo_parameters[0].term, &final_environment)
            .expect("the outer Foo.T binding should survive through Bar"),
        CompileTimeNormalForm::Concrete(type_value(int32_type))
    );
    assert_eq!(
        normalizer
            .normalize(
                CompileTimeTerm::RigidParameter(contextual_bar_parameter),
                &final_environment,
            )
            .expect("the inner Bar.N binding should use the inner frame"),
        CompileTimeNormalForm::Concrete(checked.types().int32_value(4))
    );
    assert_eq!(
        normalizer
            .normalize(other_parameters[0].term, &final_environment)
            .expect("an unrelated same-spelled T should remain valid and rigid"),
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(
            other_parameters[0].declaration,
        )),
        "substitution is keyed by declaration identity rather than by `T`"
    );
}

#[test]
fn dependent_parameter_types_survive_recontextualized_generic_selection() {
    let mut checked = check(
        "func Foo<T: Type>(value: T) -> T { return value }\n\
         func Dependent<T: Type, V: T>() -> T { return V }\n\
         func Sink<N: Int32>() -> Int32 { return N }\n",
    );
    let (foo, _, _) = generic_parts(&checked, "Foo");
    let (dependent, dependent_parameters, _) = generic_parts(&checked, "Dependent");
    let (sink, _, _) = generic_parts(&checked, "Sink");
    let terms = CompileTimeTermStore::new();
    let int32_type_term = checked.types().int32().as_compile_time_term();
    let four = int32_term(&checked, 4);

    let specialized_foo = checked
        .specialize_generic(
            &terms,
            foo,
            [SpecializationArgument::CompileTime(int32_type_term)],
        )
        .expect("Foo<Int32> should establish the outer context");
    let foo_environment = specialized_foo.substitutions();
    let dependent_under_foo = checked
        .declarations()
        .select_content_under_substitutions(dependent.content(), foo_environment)
        .expect("the dependent generic should retain Foo's environment");
    let contextual_v = checked
        .declarations()
        .select_content_under_substitutions(
            dependent_parameters[1].declaration.content(),
            foo_environment,
        )
        .expect("Dependent.V is introduced in the generic's parent context");
    let specialized_dependent = checked
        .specialize_generic(
            &terms,
            dependent_under_foo,
            [
                SpecializationArgument::CompileTime(int32_type_term),
                SpecializationArgument::CompileTime(four),
            ],
        )
        .expect("Dependent<Int32, 4> should check its V: T relationship");
    let sink_under_dependent = checked
        .declarations()
        .select_content_under_substitutions(sink.content(), specialized_dependent.substitutions())
        .expect("Sink should inherit the completed dependent specialization");
    let specialized_sink = checked
        .specialize_generic(
            &terms,
            sink_under_dependent,
            [SpecializationArgument::CompileTime(
                CompileTimeTerm::RigidParameter(contextual_v),
            )],
        )
        .expect("V should normalize to 4 and retain its substituted type Int32");

    let sink_frame = checked
        .declarations()
        .substitution_environment(specialized_sink.substitutions())
        .expect("the successful Sink specialization should retain its argument");
    assert_eq!(sink_frame.generic(), Some(sink_under_dependent));
    assert_eq!(
        sink_frame.arguments(),
        &[CompileTimeNormalForm::Concrete(
            checked.types().int32_value(4)
        )]
    );
}

#[test]
fn definitionally_equal_arguments_intern_one_environment() {
    let mut checked = check(
        "func Foo<T: Type>(value: T) -> T { return value }\n\
         func Bar<N: Int32>() -> Int32 { return N }\n\
         func Other<N: Int32>() -> Int32 { return N }\n",
    );
    let (foo, _, _) = generic_parts(&checked, "Foo");
    let (bar, _, _) = generic_parts(&checked, "Bar");
    let (other, _, _) = generic_parts(&checked, "Other");
    let mut terms = CompileTimeTermStore::new();
    let int32_type_term = checked.types().int32().as_compile_time_term();
    let four = int32_term(&checked, 4);
    let three_plus_one = terms
        .intrinsic_application(
            CompileTimeIntrinsic::IntegerAdd,
            [int32_term(&checked, 3), int32_term(&checked, 1)],
        )
        .expect("integer addition has two operands");
    let count_before_bar = checked.declarations().substitution_environment_count();

    let bar_from_sum = checked
        .specialize_generic(
            &terms,
            bar,
            [SpecializationArgument::CompileTime(three_plus_one)],
        )
        .expect("3 + 1 should normalize while specializing Bar");
    assert_eq!(
        checked.declarations().substitution_environment_count(),
        count_before_bar + 1
    );
    let bar_from_four = checked
        .specialize_generic(&terms, bar, [SpecializationArgument::CompileTime(four)])
        .expect("4 should specialize the same Bar instance");

    assert_eq!(bar_from_sum, bar_from_four);
    assert_eq!(
        checked.declarations().substitution_environment_count(),
        count_before_bar + 1,
        "equivalent normalized arguments should reuse the first interned frame"
    );
    let canonical_bar_frame = checked
        .declarations()
        .substitution_environment(bar_from_sum.substitutions())
        .expect("the canonical Bar frame should resolve");
    assert_eq!(canonical_bar_frame.generic(), Some(bar));
    assert_eq!(
        canonical_bar_frame.arguments(),
        &[CompileTimeNormalForm::Concrete(
            checked.types().int32_value(4)
        )]
    );

    let specialized_foo = checked
        .specialize_generic(
            &terms,
            foo,
            [SpecializationArgument::CompileTime(int32_type_term)],
        )
        .expect("Foo<Int32> should create an outer context");
    let bar_under_foo = checked
        .declarations()
        .select_content_under_substitutions(bar.content(), specialized_foo.substitutions())
        .expect("Bar content should retain the selected outer context");
    let nested_bar = checked
        .specialize_generic(
            &terms,
            bar_under_foo,
            [SpecializationArgument::CompileTime(four)],
        )
        .expect("Bar<4> under Foo<Int32> should specialize");
    let other_four = checked
        .specialize_generic(&terms, other, [SpecializationArgument::CompileTime(four)])
        .expect("Other<4> should specialize independently");

    assert_ne!(
        nested_bar.substitutions(),
        bar_from_four.substitutions(),
        "the inherited parent is part of canonical environment identity"
    );
    assert_ne!(
        other_four.substitutions(),
        bar_from_four.substitutions(),
        "the exact generic content binder is part of canonical environment identity"
    );
}

#[test]
fn failed_specializations_leave_the_environment_store_unchanged() {
    let mut checked = check(
        "func choose<T: Type, V: T>(value: T) -> T { return value }\n\
         func Bar<N: Int32>() -> Int32 { return N }\n\
         func ordinary() -> Int32 { return 0 }\n",
    );
    let (choose, choose_parameters, _) = generic_parts(&checked, "choose");
    let (bar, _, _) = generic_parts(&checked, "Bar");
    let ordinary = ordinary_declaration_named(&checked, "ordinary");
    let foreign = check("func Bar<N: Int32>() -> Int32 { return N }\n");
    let (foreign_bar, _, _) = generic_parts(&foreign, "Bar");
    let mut terms = CompileTimeTermStore::new();
    let int32_type = checked.types().int32();
    let int32_type_term = int32_type.as_compile_time_term();
    let four = int32_term(&checked, 4);
    let poison = CompileTimeTerm::error(int32_type);
    let overflow = terms
        .intrinsic_application(
            CompileTimeIntrinsic::IntegerAdd,
            [int32_term(&checked, i32::MAX), int32_term(&checked, 1)],
        )
        .expect("integer addition has two operands");

    let count = checked.declarations().substitution_environment_count();
    let error = checked
        .specialize_generic(
            &terms,
            choose,
            [SpecializationArgument::CompileTime(int32_type_term)],
        )
        .expect_err("choose requires both T and V");
    assert!(matches!(
        error,
        GenericSpecializationError::WrongArgumentCount {
            generic,
            expected: 2,
            actual: 1,
        } if generic == choose
    ));
    assert_environment_count(&checked, count);

    let error = checked
        .specialize_generic(
            &terms,
            choose,
            [
                SpecializationArgument::CompileTime(four),
                SpecializationArgument::CompileTime(four),
            ],
        )
        .expect_err("the first argument must itself be a type value");
    let GenericSpecializationError::ArgumentTypeMismatch {
        argument_index,
        parameter,
        expected,
        actual,
        ..
    } = error
    else {
        panic!("the first argument should report a structured type mismatch");
    };
    assert_eq!(argument_index, 0);
    assert_eq!(parameter, choose_parameters[0].declaration);
    assert_eq!(
        expected,
        CompileTimeNormalForm::Concrete(type_value(checked.types().type_classifier()))
    );
    assert_eq!(
        actual,
        CompileTimeNormalForm::Concrete(type_value(int32_type))
    );
    assert_environment_count(&checked, count);

    let error = checked
        .specialize_generic(
            &terms,
            choose,
            [
                SpecializationArgument::CompileTime(int32_type_term),
                SpecializationArgument::CompileTime(int32_type_term),
            ],
        )
        .expect_err("after T = Int32, V must be an Int32 value rather than the Int32 type");
    let GenericSpecializationError::ArgumentTypeMismatch {
        argument_index,
        parameter,
        expected,
        actual,
        ..
    } = error
    else {
        panic!("the dependent argument should report a structured type mismatch");
    };
    assert_eq!(argument_index, 1);
    assert_eq!(parameter, choose_parameters[1].declaration);
    assert_eq!(
        expected,
        CompileTimeNormalForm::Concrete(type_value(int32_type))
    );
    assert_eq!(
        actual,
        CompileTimeNormalForm::Concrete(type_value(checked.types().type_classifier()))
    );
    assert_environment_count(&checked, count);

    let error = checked
        .specialize_generic(
            &terms,
            choose,
            [
                SpecializationArgument::CompileTime(int32_type_term),
                SpecializationArgument::RuntimeOnly {
                    checked_type: int32_type,
                },
            ],
        )
        .expect_err("a runtime Int32 cannot satisfy a compile-time V: Int32 parameter");
    assert!(matches!(
        error,
        GenericSpecializationError::RuntimeOnlyArgument {
            argument_index: 1,
            checked_type,
            ..
        } if checked_type == checked.types().int32()
    ));
    assert_environment_count(&checked, count);

    let error = checked
        .specialize_generic(&terms, bar, [SpecializationArgument::CompileTime(poison)])
        .expect_err("poison must not become a canonical specialization argument");
    assert!(matches!(
        error,
        GenericSpecializationError::PoisonedArgument {
            argument_index: 0,
            ..
        }
    ));
    assert_environment_count(&checked, count);

    let error = checked
        .specialize_generic(&terms, bar, [SpecializationArgument::CompileTime(overflow)])
        .expect_err("overflow must abort specialization before interning");
    assert!(matches!(
        error,
        GenericSpecializationError::ArgumentNormalization {
            argument_index: 0,
            source: CompileTimeNormalizationError::IntegerOverflow {
                intrinsic: CompileTimeIntrinsic::IntegerAdd,
                ..
            },
            ..
        }
    ));
    assert_environment_count(&checked, count);

    let error = checked
        .specialize_generic(&terms, ordinary, [])
        .expect_err("ordinary content is not a generic binder");
    assert!(matches!(
        error,
        GenericSpecializationError::NotGeneric { declaration }
            if declaration == ordinary
    ));
    assert_environment_count(&checked, count);

    let error = checked
        .specialize_generic(
            &terms,
            foreign_bar,
            [SpecializationArgument::CompileTime(four)],
        )
        .expect_err("a declaration from another checked program cannot be specialized here");
    assert!(matches!(
        error,
        GenericSpecializationError::ForeignDeclaration { declaration }
            if declaration == foreign_bar
    ));
    assert_environment_count(&checked, count);

    let valid = checked
        .specialize_generic(&terms, bar, [SpecializationArgument::CompileTime(four)])
        .expect("a valid request should still commit one complete frame");
    assert_eq!(
        checked.declarations().substitution_environment_count(),
        count + 1
    );
    let frame = checked
        .declarations()
        .substitution_environment(valid.substitutions())
        .expect("the committed frame should resolve");
    assert_eq!(frame.generic(), Some(bar));
    assert_eq!(
        frame.arguments(),
        &[CompileTimeNormalForm::Concrete(
            checked.types().int32_value(4)
        )]
    );
}

#[derive(Clone, Copy)]
struct ParameterParts {
    declaration: DeclRef,
    term: CompileTimeTerm,
}

fn generic_parts(
    program: &CheckedProgram,
    name: &str,
) -> (DeclRef, Vec<ParameterParts>, lace_sema::DeclContentID) {
    let generic = generic_named(program, name);
    let HIRDeclaration::Function(inner) = generic.inner_declaration() else {
        panic!("the generic wrapper should contain function content");
    };
    let parameters = generic
        .parameters()
        .iter()
        .map(|parameter| ParameterParts {
            declaration: parameter.declaration(),
            term: parameter.term(),
        })
        .collect();

    (
        generic.declaration(),
        parameters,
        inner.declaration().content(),
    )
}

fn generic_named<'program>(
    program: &'program CheckedProgram,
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

fn ordinary_declaration_named(program: &CheckedProgram, name: &str) -> DeclRef {
    program.modules()[0]
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => {
                Some(function.declaration())
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected an ordinary function named `{name}`"))
}

fn int32_term(program: &CheckedProgram, value: i32) -> CompileTimeTerm {
    CompileTimeTerm::Concrete(program.types().int32_value(value))
}

fn type_value(checked_type: lace_sema::CheckedTypeTerm) -> lace_sema::ConcreteValue {
    let CompileTimeTerm::Concrete(value) = checked_type.as_compile_time_term() else {
        panic!("a builtin type should embed as a concrete type value");
    };
    value
}

fn assert_environment_count(program: &CheckedProgram, expected: usize) {
    assert_eq!(
        program.declarations().substitution_environment_count(),
        expected,
        "a rejected specialization must not partially intern an environment"
    );
}

fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(&module).expect("the specialization fixture should check parametrically")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("generic-specialization-contract.lace", text);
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
