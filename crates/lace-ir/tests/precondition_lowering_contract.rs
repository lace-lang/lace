//! Cross-phase contracts for standard precondition termination.
//!
//! A user call retains the ordinary prelude wrapper edge. Only the wrapper's
//! exact hidden kernel call ends its block with a `Trap` terminator. Generic
//! planning and monomorphic sealing preserve both facts, while a same-named
//! user function remains an ordinary call followed by an ordinary return.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_ir::{
    dump_monomorphic_lir, dump_monomorphization_plan, dump_type_specialized_lir,
    lower_checked_program, monomorphize_lir, plan_monomorphic_specializations,
    GenericLIRCallableReference, GenericLIRFunction, GenericLIRInstructionKind,
    GenericLIRKernelIntrinsic, GenericLIRProgram, GenericLIRTerminatorKind, MonomorphicLIRCallable,
    MonomorphicLIRFunction, MonomorphicLIRInstructionKind, MonomorphicLIRKernelIntrinsic,
    MonomorphicLIRProgram, MonomorphicLIRTerminatorKind, MonomorphicLIRType,
};
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
    PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

const SOURCE: &str = "func require(condition: Bool) { precondition(condition) }\n\
                      func __lace_trap() {}\n\
                      func counterfeit() -> Int32 { __lace_trap(); return 7 }\n";

#[test]
fn exact_precondition_termination_survives_every_lir_boundary() {
    let generic = generic_program();
    let require = generic_function_named(&generic, "require");
    let precondition = only_called_generic_function(&generic, require);
    assert_eq!(
        generic_function_name(&generic, precondition),
        "precondition"
    );

    let [condition] = require.parameters() else {
        panic!("require should retain one condition parameter");
    };
    let [require_block] = require.blocks() else {
        panic!("require should remain straight-line");
    };
    let require_call = require_block
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::Call {
                    callable: GenericLIRCallableReference::Function(_),
                    ..
                }
            )
        })
        .expect("require should retain one ordinary wrapper call");
    assert!(matches!(
        require_call.kind(),
        GenericLIRInstructionKind::Call {
            callable: GenericLIRCallableReference::Function(wrapper),
            arguments,
            ..
        } if wrapper.template() == precondition.id() && arguments == &[condition.value()]
    ));

    let (trap_call, trap_terminator) = precondition
        .blocks()
        .iter()
        .find_map(|block| {
            block.instructions().iter().find_map(|instruction| {
                matches!(
                    instruction.kind(),
                    GenericLIRInstructionKind::Call {
                        callable: GenericLIRCallableReference::KernelIntrinsic(
                            GenericLIRKernelIntrinsic::Trap
                        ),
                        arguments,
                        ..
                    } if arguments.is_empty()
                )
                .then_some((instruction, block.terminator()))
            })
        })
        .expect("the standard wrapper should retain its exact hidden trap call");
    assert_eq!(trap_call.result_type(), precondition.return_type());
    assert!(matches!(
        trap_terminator.kind(),
        GenericLIRTerminatorKind::Trap
    ));

    let counterfeit = generic_function_named(&generic, "counterfeit");
    assert!(counterfeit
        .blocks()
        .iter()
        .all(|block| !matches!(block.terminator().kind(), GenericLIRTerminatorKind::Trap)));
    assert!(counterfeit.blocks().iter().any(|block| {
        block.instructions().iter().any(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::Call {
                    callable: GenericLIRCallableReference::Function(_),
                    ..
                }
            )
        })
    }));

    let plan = plan_monomorphic_specializations(&generic)
        .expect("the precondition call graph should form one closed plan");
    let monomorphic = monomorphize_lir(&generic)
        .expect("the precondition fixture should enter sealed runtime LIR");
    let sealed_precondition = monomorphic_function_named(&monomorphic, "precondition");
    let (sealed_call, sealed_terminator) = sealed_precondition
        .blocks()
        .iter()
        .find_map(|block| {
            block.instructions().iter().find_map(|instruction| {
                matches!(
                    instruction.kind(),
                    MonomorphicLIRInstructionKind::Call {
                        callable: MonomorphicLIRCallable::KernelIntrinsic(
                            MonomorphicLIRKernelIntrinsic::Trap
                        ),
                        arguments,
                        ..
                    } if arguments.is_empty()
                )
                .then_some((instruction, block.terminator()))
            })
        })
        .expect("sealed precondition should retain one exact trap edge");
    assert_eq!(sealed_call.result_type(), MonomorphicLIRType::Unit);
    assert!(matches!(
        sealed_terminator.kind(),
        MonomorphicLIRTerminatorKind::Trap
    ));

    let sealed_counterfeit = monomorphic_function_named(&monomorphic, "counterfeit");
    assert!(sealed_counterfeit.blocks().iter().all(|block| !matches!(
        block.terminator().kind(),
        MonomorphicLIRTerminatorKind::Trap
    )));

    for dump in [
        dump_monomorphization_plan(&generic, &plan),
        dump_type_specialized_lir(&generic, &plan),
        dump_monomorphic_lir(&monomorphic),
    ] {
        assert!(
            dump.lines().any(|line| line.trim() == "trap"),
            "every closed LIR presentation should expose exact noncontinuation:\n{dump}",
        );
    }
}

fn generic_program() -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude_source = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_source = sources.add_source("precondition-lowering-contract.lace", SOURCE);
    let prelude = parse_module(&sources, prelude_source);
    let user = parse_module(&sources, user_source);
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the standard precondition fixture should check");
    lower_checked_program(&checked).expect("the checked fixture should lower to generic LIR")
}

fn only_called_generic_function<'program>(
    program: &'program GenericLIRProgram,
    caller: &GenericLIRFunction,
) -> &'program GenericLIRFunction {
    let [block] = caller.blocks() else {
        panic!("the caller should retain one block");
    };
    let instruction = block
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::Call {
                    callable: GenericLIRCallableReference::Function(_),
                    ..
                }
            )
        })
        .expect("the caller should retain one ordinary call");
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(callee),
        ..
    } = instruction.kind()
    else {
        panic!("the user call should select one ordinary function");
    };
    program
        .function(callee.template())
        .expect("the selected function belongs to the same generic program")
}

fn generic_function_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| generic_function_name(program, function) == name)
        .unwrap_or_else(|| panic!("`{name}` should lower to generic LIR"))
}

fn generic_function_name<'program>(
    program: &'program GenericLIRProgram,
    function: &GenericLIRFunction,
) -> &'program str {
    let declaration = program
        .declaration(function.declaration())
        .expect("a function declaration belongs to its generic program");
    program
        .binding(declaration.binding())
        .and_then(|binding| binding.name().text())
        .expect("source functions retain their diagnostic spelling")
}

fn monomorphic_function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == name)
        .unwrap_or_else(|| panic!("`{name}` should survive monomorphic sealing"))
}

fn parse_module(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}
