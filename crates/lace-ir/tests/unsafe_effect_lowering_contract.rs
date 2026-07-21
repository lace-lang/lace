//! LIR preservation contracts for unsafe callable effects and call authorization.
//!
//! Unsafety is checked source evidence, not runtime data. Generic and
//! monomorphic LIR retain it so publication and later foreign-call lowering can
//! audit the exact callable and call site without adding an SSA operand or
//! changing the function ABI. Structural function types retain the same effect
//! as part of their compile-time identity.

use lace_ir::{
    dump_lir_program, lower_checked_program, monomorphize_lir, GenericLIRCompileTimeTermKind,
    GenericLIRFunction, GenericLIRInstructionKind, GenericLIRProgram, LIRCallAuthorization,
    LIRCallableEffects, MonomorphicLIRFunction, MonomorphicLIRInstructionKind,
    MonomorphicLIRProgram,
};

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;

#[test]
fn exact_unsafe_call_evidence_survives_both_lir_boundaries_without_an_operand() {
    let source = "unsafe func inspect(value: Int32) -> Int32 { return value }\n\
                  func main() -> Int32 { return unsafe inspect(7) }\n";
    let generic = lower(source);
    let unsafe_function = generic_function_named(&generic, "inspect");
    let main = generic_function_named(&generic, "main");
    let generic_call = only_generic_call(main);

    assert_eq!(unsafe_function.effects(), LIRCallableEffects::UNSAFE);
    assert_eq!(main.effects(), LIRCallableEffects::SAFE);

    let GenericLIRInstructionKind::Call {
        arguments,
        authorization,
        ..
    } = generic_call.kind()
    else {
        panic!("main should contain one direct call");
    };
    let LIRCallAuthorization::ExplicitUnsafe { marker_span } = authorization else {
        panic!("the call should retain its explicit unsafe authorization");
    };
    assert_eq!(
        arguments.len(),
        1,
        "authorization must not become an operand"
    );
    assert_eq!(marker_span.len(), "unsafe".len());
    let complete_call = source
        .rfind("unsafe inspect(7)")
        .expect("the fixture should contain its marked call");
    let source_span = generic_call
        .source_span()
        .expect("a source-lowered call should retain its complete source span");
    assert_eq!(source_span.start().offset(), complete_call);
    assert_eq!(source_span.len(), "unsafe inspect(7)".len());

    let monomorphic =
        monomorphize_lir(&generic).expect("closed unsafe direct calls should monomorphize");
    let unsafe_function = monomorphic_function_named(&monomorphic, "inspect");
    let main = monomorphic_function_named(&monomorphic, "main");

    assert_eq!(unsafe_function.effects(), LIRCallableEffects::UNSAFE);
    assert_eq!(main.effects(), LIRCallableEffects::SAFE);
    let MonomorphicLIRInstructionKind::Call {
        arguments,
        authorization,
        ..
    } = only_monomorphic_call(main).kind()
    else {
        panic!("monomorphic main should contain one direct call");
    };
    assert_eq!(
        arguments.len(),
        1,
        "authorization must remain non-runtime data"
    );
    assert!(matches!(
        authorization,
        LIRCallAuthorization::ExplicitUnsafe { .. }
    ));
}

#[test]
fn structural_function_type_effects_survive_specialization_identity() {
    let generic = lower(
        "func remember<T: Type>() -> Unit {}\n\
         func main() -> Unit {\n\
             remember<Func (Int32) -> Unit>()\n\
             remember<Func (Int32) unsafe -> Unit>()\n\
         }\n",
    );
    let main = generic_function_named(&generic, "main");
    let effects = main
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter_map(|instruction| {
            let GenericLIRInstructionKind::Call {
                callable: lace_ir::GenericLIRCallableReference::Function(callable),
                ..
            } = instruction.kind()
            else {
                return None;
            };
            let environment = generic.environment(callable.environment())?;
            let lace_ir::GenericLIRSubstitutionEnvironmentKind::Frame { arguments, .. } =
                environment.kind()
            else {
                return None;
            };
            let [argument] = arguments.as_slice() else {
                return None;
            };
            let term = generic.term(*argument)?;
            let GenericLIRCompileTimeTermKind::FunctionType { effects, .. } = term.kind() else {
                return None;
            };
            Some(*effects)
        })
        .collect::<Vec<_>>();

    assert_eq!(
        effects,
        [LIRCallableEffects::SAFE, LIRCallableEffects::UNSAFE]
    );
    assert!(dump_lir_program(&generic).contains("Func (Int32) unsafe -> Unit"));

    let monomorphic = monomorphize_lir(&generic)
        .expect("compile-time-only unsafe function types require no callable-value ABI");
    assert_eq!(
        monomorphic
            .functions()
            .iter()
            .filter(|function| function.display_name() == "remember")
            .count(),
        2,
        "safe and unsafe function types must remain distinct specialization keys"
    );
}

fn lower(source: &str) -> GenericLIRProgram {
    let module = StandardKernelModule::parse("unsafe-effect-lowering-contract.lace", source);
    let checked = lace_sema::check_module(module.kernel_input(), module.module())
        .expect("the unsafe lowering contract should pass semantic analysis");
    lower_checked_program(&checked).expect("the unsafe program should lower to generic LIR")
}

fn generic_function_named<'program>(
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
        .unwrap_or_else(|| panic!("expected generic function `{name}`"))
}

fn monomorphic_function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == name)
        .unwrap_or_else(|| panic!("expected monomorphic function `{name}`"))
}

fn only_generic_call(function: &GenericLIRFunction) -> &lace_ir::GenericLIRInstruction {
    function
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .find(|instruction| matches!(instruction.kind(), GenericLIRInstructionKind::Call { .. }))
        .expect("the function should contain one call")
}

fn only_monomorphic_call(function: &MonomorphicLIRFunction) -> &lace_ir::MonomorphicLIRInstruction {
    function
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .find(|instruction| {
            matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::Call { .. }
            )
        })
        .expect("the function should contain one call")
}
