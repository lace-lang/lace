//! Publication contracts for external callable identities in witness tables.
//!
//! Checked lowering is the only production constructor of these mappings.
//! These tests begin with that valid graph, then mutate only the selected
//! requirement target and rerun the whole-program seal. This isolates
//! same-program ownership from semantic requirement selection: lowering trusts
//! the selected declaration, while publication must still reject an otherwise
//! plausible owner-qualified identity copied from another LIR program.

use std::any::Any;
use std::panic::{catch_unwind, AssertUnwindSafe};

use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    SemanticProgramInput, EMBEDDED_KERNEL_SOURCE, EMBEDDED_KERNEL_SOURCE_NAME,
};
use lace_source::SourceManager;
use lace_target::{resolve_target, ForeignCallingConvention, Target};

use crate::semantic_test_support::parse_plain_module;
use crate::{
    GenericLIRCallableReference, GenericLIRConformanceWitnessID, GenericLIREvidence,
    GenericLIRInstructionKind, GenericLIRProgram, GenericLIRRequirementImplementationReference,
    GenericLIRSubstitutionEnvironmentKind,
};

const C_SOURCE: &str = "target(c_int) type Int;\n\
                        target(c_size) type Size;\n\
                        target(c_raw_pointer) type RawPtr;\n\
                        target(c_pointer) type Ptr<T>;\n\
                        target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n\
                        interface TargetEquality {\n\
                            func equal(left lhs: Int, right rhs: Int) -> Bool\n\
                        }\n\
                        implement TargetEquality for Unit {}\n\
                        func retain_target<T: TargetEquality>(value: T) -> T { return value }\n";

const PRIMARY_SOURCE: &str = "import C\n\
     foreign(\"C\", symbol: \"release_symbol\") unsafe func release(value: Unit);\n\
     interface Resource { unsafe func release(value: Unit) -> Unit }\n\
     implement Resource for Int32 {}\n\
     func retain_resource<T: Resource>(value: T) -> T { return value }\n\
     func carry_foreign(value: Int32) -> Int32 { return retain_resource(value) }\n\
     func carry_target(value: Unit) -> Unit { return C.retain_target(value) }\n";

#[derive(Clone, Copy, Debug)]
enum ExternalWitnessKind {
    ForeignFunction,
    CompilerOperation,
}

impl ExternalWitnessKind {
    const ALL: [Self; 2] = [Self::ForeignFunction, Self::CompilerOperation];

    const fn caller_name(self) -> &'static str {
        match self {
            Self::ForeignFunction => "carry_foreign",
            Self::CompilerOperation => "carry_target",
        }
    }

    const fn expected_owner_failure(self) -> &'static str {
        match self {
            Self::ForeignFunction => {
                "foreign requirement implementations belong to their generic LIR program"
            }
            Self::CompilerOperation => {
                "compiler-operation requirement implementations belong to their generic LIR program"
            }
        }
    }

    fn selects(self, implementation: GenericLIRRequirementImplementationReference) -> bool {
        matches!(
            (self, implementation),
            (
                Self::ForeignFunction,
                GenericLIRRequirementImplementationReference::ForeignFunction(_)
            ) | (
                Self::CompilerOperation,
                GenericLIRRequirementImplementationReference::CompilerOperation(_)
            )
        )
    }
}

#[test]
fn lowered_external_witness_targets_survive_republication() {
    let Some(mut program) = lower_fixture() else {
        return;
    };

    for kind in ExternalWitnessKind::ALL {
        let (witness, implementation) = selected_external_target(&program, kind);
        program.replace_test_witness_requirement_implementation(witness, 0, implementation);
    }
}

#[test]
fn external_witness_targets_reject_cross_program_identities() {
    for kind in ExternalWitnessKind::ALL {
        let Some(mut program) = lower_fixture() else {
            return;
        };
        let other = lower_fixture().expect("the supported host remains supported");
        let (witness, _) = selected_external_target(&program, kind);
        let (_, transplanted_implementation) = selected_external_target(&other, kind);

        let panic = catch_unwind(AssertUnwindSafe(|| {
            program.replace_test_witness_requirement_implementation(
                witness,
                0,
                transplanted_implementation,
            );
        }))
        .expect_err("a cross-program witness target should fail the publication seal");
        let message = panic_message(panic);
        let expected = kind.expected_owner_failure();
        assert!(
            message.contains(expected),
            "{kind:?} should fail with {expected}, got {message}",
        );
    }
}

fn selected_external_target(
    program: &GenericLIRProgram,
    kind: ExternalWitnessKind,
) -> (
    GenericLIRConformanceWitnessID,
    GenericLIRRequirementImplementationReference,
) {
    let function = program
        .functions()
        .iter()
        .find(|function| {
            program
                .declaration(function.declaration())
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                == Some(kind.caller_name())
        })
        .unwrap_or_else(|| panic!("the fixture should retain {}", kind.caller_name()));
    let [instruction] = function.blocks()[0].instructions() else {
        panic!("the witness-carrying function should contain one generic call")
    };
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(callee),
        ..
    } = instruction.kind()
    else {
        panic!("the witness-carrying function should call one generic template")
    };
    let environment = program
        .environment(callee.environment())
        .expect("the generic call environment should resolve");
    let GenericLIRSubstitutionEnvironmentKind::Frame { evidence, .. } = environment.kind() else {
        panic!("the generic call should retain one substitution frame")
    };
    let [GenericLIREvidence::Concrete(witness)] = evidence.as_slice() else {
        panic!("the generic call should retain one concrete witness")
    };
    let witness_data = program
        .conformance_witness(*witness)
        .expect("the call's witness should resolve");
    let [mapping] = witness_data.requirements() else {
        panic!("the fixture witness should retain one requirement mapping")
    };
    let implementation = mapping.implementation();
    assert!(
        kind.selects(implementation),
        "the fixture call should carry the expected external witness kind",
    );
    (*witness, implementation)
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

/// Lowers one graph containing both external witness-target categories.
///
/// The fixture is skipped when the host target cannot authenticate the C
/// component and foreign declaration. A supported host must publish both
/// witnesses together so the tests can compare identical structural positions
/// whose owner-qualified targets are nevertheless not interchangeable.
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
    );
    let c = parse_plain_module(&mut sources, "generic-witness-validation-c.lace", C_SOURCE);
    let primary = parse_plain_module(
        &mut sources,
        "generic-witness-validation-primary.lace",
        PRIMARY_SOURCE,
    );
    let c_chunks = [ModuleSyntaxInput::new(0, &c)];
    let primary_chunks = [ModuleSyntaxInput::new(1, &primary)];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &c_chunks),
    )];
    let known_modules = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available_modules = [EnvironmentModuleRole::C];
    let checked = check_semantic_program(
        KernelSyntaxInput::new(&kernel),
        SemanticProgramInput::new_for_target(
            target,
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
    .expect("the external witness publication fixture should pass semantic checking");

    Some(
        crate::lower_checked_program(&checked)
            .expect("the external witness publication fixture should lower to generic LIR"),
    )
}
