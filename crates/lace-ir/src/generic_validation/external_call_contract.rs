//! Publication contracts for bodyless callable identities.
//!
//! Checked source normally makes every call below well formed. These tests
//! deliberately mutate one already-lowered function, then republish it through
//! the whole-program invariant seal. Exercising foreign and compiler operations
//! together guards the shared logical-signature rule without conflating either
//! identity with an ordinary function template or kernel intrinsic.

use std::any::Any;
use std::panic::{catch_unwind, AssertUnwindSafe};

use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    SemanticProgramInput, EMBEDDED_KERNEL_SOURCE, EMBEDDED_KERNEL_SOURCE_NAME,
};
use lace_source::SourceManager;
use lace_target::{resolve_target, ForeignCallingConvention, Target};

use crate::{
    GenericLIRCallableReference, GenericLIRFunction, GenericLIRInstructionKind, GenericLIRProgram,
    LIRCallAuthorization,
};

const C_SOURCE: &str = "target(c_int) type Int;\n\
                        target(c_size) type Size;\n\
                        target(c_raw_pointer) type RawPtr;\n\
                        target(c_pointer) type Ptr<T>;\n\
                        target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";

const PRIMARY_SOURCE: &str =
    "import C\n\
     foreign(\"C\", symbol: \"external_identity\") unsafe func external_identity(value: Unit) -> Unit;\n\
     func call_foreign(value: Unit, wrong: Bool) -> Unit {\n\
         return unsafe external_identity(value)\n\
     }\n\
     func call_target(left: C.Int, right: C.Int, wrong: Unit) -> Bool {\n\
         return C.equal(left: left, right: right)\n\
     }\n";

#[derive(Clone, Copy, Debug)]
enum BodylessCallKind {
    ForeignFunction,
    CompilerOperation,
}

impl BodylessCallKind {
    const ALL: [Self; 2] = [Self::ForeignFunction, Self::CompilerOperation];

    const fn function_name(self) -> &'static str {
        match self {
            Self::ForeignFunction => "call_foreign",
            Self::CompilerOperation => "call_target",
        }
    }

    const fn wrong_operand_ordinal(self) -> usize {
        match self {
            Self::ForeignFunction => 1,
            Self::CompilerOperation => 2,
        }
    }

    const fn wrong_result_ordinal(self) -> usize {
        match self {
            Self::ForeignFunction => 1,
            Self::CompilerOperation => 2,
        }
    }

    const fn expected_identity_failure(self) -> &'static str {
        match self {
            Self::ForeignFunction => "called foreign functions belong to their generic LIR program",
            Self::CompilerOperation => {
                "called compiler operations belong to their generic LIR program"
            }
        }
    }

    const fn expected_contract_term(self) -> &'static str {
        match self {
            Self::ForeignFunction => "foreign-function",
            Self::CompilerOperation => "compiler-operation",
        }
    }
}

#[test]
fn exact_bodyless_call_contracts_survive_publication() {
    let Some(mut program) = lower_fixture() else {
        return;
    };

    for kind in BodylessCallKind::ALL {
        let function = function_named(&program, kind.function_name()).clone();
        program.replace_test_function(function);
    }
}

#[test]
fn bodyless_calls_reject_cross_program_identities() {
    for kind in BodylessCallKind::ALL {
        assert_mutation_fails(
            kind,
            kind.expected_identity_failure(),
            |_program, function| {
                let foreign_program =
                    lower_fixture().expect("the supported host remains supported");
                *callable_mut(function) =
                    *callable(function_named(&foreign_program, kind.function_name()));
            },
        );
    }
}

#[test]
fn bodyless_calls_reject_the_wrong_logical_arity() {
    for kind in BodylessCallKind::ALL {
        let expected = format!(
            "a generic LIR {} call supplies exactly one operand per logical parameter",
            kind.expected_contract_term()
        );
        assert_mutation_fails(kind, &expected, |_program, function| {
            call_arguments_mut(function).clear();
        });
    }
}

#[test]
fn bodyless_calls_reject_an_operand_with_the_wrong_logical_type() {
    for kind in BodylessCallKind::ALL {
        let expected = format!(
            "a generic LIR {} call operand has its logical parameter type",
            kind.expected_contract_term()
        );
        assert_mutation_fails(kind, &expected, |_program, function| {
            let wrong = function.parameters[kind.wrong_operand_ordinal()].value;
            call_arguments_mut(function)[0] = wrong;
        });
    }
}

#[test]
fn bodyless_calls_reject_the_wrong_logical_result_type() {
    for kind in BodylessCallKind::ALL {
        let expected = format!(
            "a generic LIR {} call result has its logical callable result type",
            kind.expected_contract_term()
        );
        assert_mutation_fails(kind, &expected, |_program, function| {
            let wrong = function.parameters[kind.wrong_result_ordinal()].type_;
            only_call_mut(function).result_type = wrong;
        });
    }
}

#[test]
fn bodyless_calls_reject_authorization_that_disagrees_with_effects() {
    for kind in BodylessCallKind::ALL {
        let expected = format!(
            "a generic LIR {} call authorization matches its selected callable effects",
            kind.expected_contract_term()
        );
        assert_mutation_fails(kind, &expected, |_program, function| {
            let span = only_call_mut(function)
                .source_span
                .expect("source calls retain diagnostic spans");
            *call_authorization_mut(function) = match kind {
                BodylessCallKind::ForeignFunction => LIRCallAuthorization::Unmarked,
                BodylessCallKind::CompilerOperation => {
                    LIRCallAuthorization::ExplicitUnsafe { marker_span: span }
                }
            };
        });
    }
}

fn assert_mutation_fails(
    kind: BodylessCallKind,
    expected: &str,
    mutate: impl FnOnce(&mut GenericLIRProgram, &mut GenericLIRFunction),
) {
    let Some(mut program) = lower_fixture() else {
        return;
    };
    let mut function = function_named(&program, kind.function_name()).clone();
    mutate(&mut program, &mut function);
    let panic = catch_unwind(AssertUnwindSafe(|| {
        program.replace_test_function(function);
    }))
    .expect_err("the malformed bodyless call should fail the publication seal");
    let message = panic_message(panic);
    assert!(
        message.contains(expected),
        "{kind:?} should fail with `{expected}`, got `{message}`"
    );
}

fn callable(function: &GenericLIRFunction) -> &GenericLIRCallableReference {
    let GenericLIRInstructionKind::Call { callable, .. } = only_call(function).kind() else {
        panic!("the bodyless call fixture should lower one call instruction")
    };
    callable
}

fn callable_mut(function: &mut GenericLIRFunction) -> &mut GenericLIRCallableReference {
    let GenericLIRInstructionKind::Call { callable, .. } = &mut only_call_mut(function).kind else {
        panic!("the bodyless call fixture should lower one call instruction")
    };
    callable
}

fn call_arguments_mut(function: &mut GenericLIRFunction) -> &mut Vec<crate::GenericLIRValueID> {
    let GenericLIRInstructionKind::Call { arguments, .. } = &mut only_call_mut(function).kind
    else {
        panic!("the bodyless call fixture should lower one call instruction")
    };
    arguments
}

fn call_authorization_mut(function: &mut GenericLIRFunction) -> &mut LIRCallAuthorization {
    let GenericLIRInstructionKind::Call { authorization, .. } = &mut only_call_mut(function).kind
    else {
        panic!("the bodyless call fixture should lower one call instruction")
    };
    authorization
}

fn only_call(function: &GenericLIRFunction) -> &crate::GenericLIRInstruction {
    &function.blocks[0].instructions[0]
}

fn only_call_mut(function: &mut GenericLIRFunction) -> &mut crate::GenericLIRInstruction {
    &mut function.blocks[0].instructions[0]
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            program
                .declaration(function.declaration())
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                == Some(name)
        })
        .unwrap_or_else(|| panic!("{name} should lower to a function"))
}

fn panic_message(payload: Box<dyn Any + Send>) -> String {
    match payload.downcast::<String>() {
        Ok(message) => *message,
        Err(payload) => payload
            .downcast::<&'static str>()
            .map(|message| (*message).to_owned())
            .unwrap_or_else(|_| "non-string panic payload".to_owned()),
    }
}

/// Lowers one program containing both bodyless callable kinds.
///
/// The fixture is skipped on hosts whose selected target cannot admit a C
/// declaration. This mirrors the production target gate rather than weakening
/// the call-publication contract for supported hosts.
fn lower_fixture() -> Option<GenericLIRProgram> {
    let target = resolve_target(Target::Host);
    if target.c_abi().is_none()
        || !target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
    {
        return None;
    }

    let mut sources = SourceManager::new();
    let kernel = parse_plain_module(
        &mut sources,
        EMBEDDED_KERNEL_SOURCE_NAME,
        EMBEDDED_KERNEL_SOURCE,
    )
    .expect("the checked-in kernel should parse");
    let c = parse_plain_module(&mut sources, "generic-validation-c.lace", C_SOURCE)
        .expect("the complete C target component should parse");
    let primary = parse_plain_module(
        &mut sources,
        "generic-validation-primary.lace",
        PRIMARY_SOURCE,
    )
    .expect("the publication-contract source should parse");
    let c_chunks = [ModuleSyntaxInput::new(0, c.module())];
    let primary_chunks = [ModuleSyntaxInput::new(1, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &c_chunks),
    )];
    let known_modules = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available_modules = [EnvironmentModuleRole::C];
    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
    .expect("the bodyless call fixture should pass semantic checking");

    Some(
        crate::lower_checked_program(&checked)
            .expect("the bodyless call fixture should lower to generic LIR"),
    )
}
