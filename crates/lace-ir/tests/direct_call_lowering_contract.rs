//! Public contracts for stable generic-LIR function identity and ordinary calls.
//!
//! Checked HIR identifies declarations independently of source order and
//! overload spelling. Lowering preserves that decision in a program-owned
//! function inventory: modules retain ordered bindings, exact declaration
//! content resolves function templates, and call instructions identify both a
//! template and its (empty, for this ordinary slice) substitution environment.

use std::collections::HashSet;

use lace_ir::{
    GenericLIRBuiltinType, GenericLIRCallableReference, GenericLIRCompileTimeTermKind,
    GenericLIRConcreteValue, GenericLIRDeclarationKind, GenericLIRFunction, GenericLIRFunctionID,
    GenericLIRFunctionReference, GenericLIRInstruction, GenericLIRInstructionKind,
    GenericLIRModule, GenericLIRProgram, GenericLIRSubstitutionEnvironmentKind,
    GenericLIRTerminatorKind, GenericLIRType, GenericLIRValueID,
};
use lace_literate::TokenRange;
use lace_sema::{KernelSyntaxInput, ModuleSyntaxInput};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};

#[test]
fn parameter_passthrough_uses_one_function_local_value() {
    let program = lower("func keep(value: Int32) -> Int32 { return value }\n");
    let [module] = program.modules() else {
        panic!("one source chunk should lower to one generic LIR module")
    };
    let [function] = program.functions() else {
        panic!("keep should lower to one program-owned function template")
    };
    let [parameter] = function.parameters() else {
        panic!("keep should retain its one positional parameter")
    };
    let [block] = function.blocks() else {
        panic!("keep should lower to one entry block")
    };

    assert_eq!(function_name(&program, function), "keep");
    assert!(!function.linkage_stem().is_empty());
    assert_eq!(module_function_ids(&program, module), vec![function.id()]);
    assert_eq!(function_with_id(&program, function.id()), function);
    assert!(block.instructions().is_empty());
    assert_eq!(returned_value(block.terminator().kind()), parameter.value());
    assert_int32_type(&program, parameter.type_());
}

#[test]
fn a_forward_call_targets_the_preindexed_later_function() {
    let program = lower(
        "func caller(value: Int32) -> Int32 { return later(value) }\n\
         func later(value: Int32) -> Int32 { return value }\n",
    );
    let caller = function_named(&program, "caller", 1);
    let later = function_named(&program, "later", 1);
    let [caller_parameter] = caller.parameters() else {
        panic!("caller should retain its one parameter")
    };
    let [block] = caller.blocks() else {
        panic!("caller should lower to one entry block")
    };
    let [instruction] = block.instructions() else {
        panic!("caller should contain one direct call")
    };
    let (call, arguments) = function_call(&program, instruction);

    assert_eq!(
        module_function_ids(&program, &program.modules()[0]),
        vec![caller.id(), later.id()],
        "module membership should preserve source order while bodies resolve by ID"
    );
    assert_eq!(call.template(), later.id());
    assert_eq!(arguments, &[caller_parameter.value()]);
    assert_int32_type(&program, instruction.result_type());
    assert_eq!(
        returned_value(block.terminator().kind()),
        instruction.result()
    );
    assert_eq!(function_with_id(&program, call.template()), later);
}

#[test]
fn a_call_can_target_a_function_in_a_later_source_chunk() {
    let program = lower_modules(&[
        "func caller(value: Int32) -> Int32 { return later(value) }\n",
        "func later(value: Int32) -> Int32 { return value }\n",
    ]);
    let caller = function_named(&program, "caller", 1);
    let later = function_named(&program, "later", 1);
    let [module] = program.modules() else {
        panic!("the two source chunks should aggregate into one logical LIR module")
    };
    let [block] = caller.blocks() else {
        panic!("caller should lower to one entry block")
    };
    let [instruction] = block.instructions() else {
        panic!("caller should contain one cross-chunk call")
    };
    let (call, _) = function_call(&program, instruction);

    assert_eq!(
        module_function_ids(&program, module),
        vec![caller.id(), later.id()],
        "the logical module should preserve chunk and declaration order"
    );
    assert_eq!(call.template(), later.id());
}

#[test]
fn mutually_recursive_calls_cross_reference_stable_function_ids() {
    let program = lower(
        "func first(value: Int32) -> Int32 { return second(value) }\n\
         func second(value: Int32) -> Int32 { return first(value) }\n",
    );
    let first = function_named(&program, "first", 1);
    let second = function_named(&program, "second", 1);

    let [first_parameter] = first.parameters() else {
        panic!("first should retain its parameter value")
    };
    let [first_block] = first.blocks() else {
        panic!("first should lower to one entry block")
    };
    let [first_instruction] = first_block.instructions() else {
        panic!("first should contain one call to second")
    };
    let (first_call, first_arguments) = function_call(&program, first_instruction);

    let [second_parameter] = second.parameters() else {
        panic!("second should retain its parameter value")
    };
    let [second_block] = second.blocks() else {
        panic!("second should lower to one entry block")
    };
    let [second_instruction] = second_block.instructions() else {
        panic!("second should contain one call to first")
    };
    let (second_call, second_arguments) = function_call(&program, second_instruction);

    assert_ne!(first.id(), second.id());
    assert_eq!(first_call.template(), second.id());
    assert_eq!(first_arguments, &[first_parameter.value()]);
    assert_eq!(
        returned_value(first_block.terminator().kind()),
        first_instruction.result()
    );
    assert_eq!(second_call.template(), first.id());
    assert_eq!(second_arguments, &[second_parameter.value()]);
    assert_eq!(
        returned_value(second_block.terminator().kind()),
        second_instruction.result()
    );
}

#[test]
fn nested_calls_thread_results_through_runtime_arguments() {
    let program = lower(
        "func sink(value: Int32) -> Int32 { return value }\n\
         func nested(value: Int32) -> Int32 { return sink(sink(value)) }\n",
    );
    let sink = function_named(&program, "sink", 1);
    let nested = function_named(&program, "nested", 1);
    let [parameter] = nested.parameters() else {
        panic!("nested should retain its parameter value")
    };
    let [block] = nested.blocks() else {
        panic!("nested should lower to one entry block")
    };
    let [inner_instruction, outer_instruction] = block.instructions() else {
        panic!("nested should lower its inner call before its outer call")
    };
    let (inner, inner_arguments) = function_call(&program, inner_instruction);
    let (outer, outer_arguments) = function_call(&program, outer_instruction);

    assert_eq!(inner.template(), sink.id());
    assert_eq!(inner_arguments, &[parameter.value()]);
    assert_int32_type(&program, inner_instruction.result_type());
    assert_eq!(outer.template(), sink.id());
    assert_eq!(outer_arguments, &[inner_instruction.result()]);
    assert_int32_type(&program, outer_instruction.result_type());
    assert_eq!(
        returned_value(block.terminator().kind()),
        outer_instruction.result()
    );
    assert_ne!(parameter.value(), inner_instruction.result());
    assert_ne!(parameter.value(), outer_instruction.result());
    assert_ne!(inner_instruction.result(), outer_instruction.result());
    assert_eq!(inner_instruction.result().function(), nested.id());
    assert_eq!(outer_instruction.result().function(), nested.id());
}

#[test]
fn a_same_spelled_user_callable_remains_an_ordinary_function_reference() {
    let program = lower(
        "func __lace_checked_add_int32(left: Int32, right: Int32) -> Int32 { return left }\n\
         func caller(left: Int32, right: Int32) -> Int32 { return __lace_checked_add_int32(left, right) }\n",
    );
    let ordinary = function_named(&program, "__lace_checked_add_int32", 2);
    let caller = function_named(&program, "caller", 2);
    let [block] = caller.blocks() else {
        panic!("the caller should lower to one entry block")
    };
    let [instruction] = block.instructions() else {
        panic!("the caller should contain one direct ordinary call")
    };
    let (call, arguments) = function_call(&program, instruction);

    assert_eq!(
        call.template(),
        ordinary.id(),
        "generic lowering must preserve semantic identity instead of rediscovering privilege by name",
    );
    assert_eq!(
        arguments,
        &[
            caller.parameters()[0].value(),
            caller.parameters()[1].value()
        ]
    );
    assert!(matches!(
        program
            .declaration(ordinary.declaration())
            .expect("the ordinary function declaration should resolve")
            .kind(),
        GenericLIRDeclarationKind::Function(function) if function == ordinary.id()
    ));
}

#[test]
fn overloads_share_a_display_name_but_not_identity_or_linkage() {
    const SOURCE: &str = "func choose(value: Int32) -> Int32 { return value }\n\
                          func choose(left: Int32, right: Int32) -> Int32 { return right }\n\
                          func select_one(value: Int32) -> Int32 { return choose(value) }\n\
                          func select_two(left: Int32, right: Int32) -> Int32 { return choose(left, right) }\n";

    let program = lower(SOURCE);
    let unary = function_named(&program, "choose", 1);
    let binary = function_named(&program, "choose", 2);
    let select_one = function_named(&program, "select_one", 1);
    let select_two = function_named(&program, "select_two", 2);

    assert_eq!(
        function_name(&program, unary),
        function_name(&program, binary)
    );
    assert_ne!(unary.id(), binary.id());
    assert_ne!(unary.linkage_stem(), binary.linkage_stem());

    let [select_one_block] = select_one.blocks() else {
        panic!("select_one should lower to one entry block")
    };
    let [unary_instruction] = select_one_block.instructions() else {
        panic!("select_one should call the unary overload")
    };
    let (unary_call, _) = function_call(&program, unary_instruction);
    let [select_two_block] = select_two.blocks() else {
        panic!("select_two should lower to one entry block")
    };
    let [binary_instruction] = select_two_block.instructions() else {
        panic!("select_two should call the binary overload")
    };
    let (binary_call, binary_arguments) = function_call(&program, binary_instruction);

    assert_eq!(unary_call.template(), unary.id());
    assert_eq!(binary_call.template(), binary.id());
    assert_eq!(
        binary_arguments,
        &[
            select_two.parameters()[0].value(),
            select_two.parameters()[1].value()
        ]
    );
    assert_eq!(function_with_id(&program, unary_call.template()), unary);
    assert_eq!(function_with_id(&program, binary_call.template()), binary);

    let linkage_names = program
        .functions()
        .iter()
        .map(GenericLIRFunction::linkage_stem)
        .collect::<HashSet<_>>();
    assert_eq!(linkage_names.len(), program.functions().len());
    assert!(linkage_names.iter().all(|name| !name.is_empty()));

    let repeated = lower(SOURCE);
    assert!(repeated.function(unary.id()).is_none());
    assert_eq!(program.functions().len(), repeated.functions().len());
    for (function, repeated_function) in program.functions().iter().zip(repeated.functions()) {
        assert_eq!(function.linkage_stem(), repeated_function.linkage_stem());
    }
}

#[test]
fn only_a_unique_valid_entry_uses_the_exact_main_linkage() {
    let program = lower(
        "func main(value: Int32) -> Int32 { return value }\n\
         func main() -> Int32 { return 0 }\n",
    );
    let invalid_overload = function_named(&program, "main", 1);
    let valid_entry = function_named(&program, "main", 0);

    assert_ne!(invalid_overload.linkage_stem(), "main");
    assert_eq!(valid_entry.linkage_stem(), "main");

    let invalid_only = lower("func main(value: Int32) -> Int32 { return value }\n");
    assert_ne!(invalid_only.functions()[0].linkage_stem(), "main");
}

#[test]
fn an_implementation_member_named_main_does_not_hide_the_module_entry() {
    let program = lower(
        "implement Int32 {\n\
             func main() -> Int32 { return 1 }\n\
         }\n\
         func main() -> Int32 { return 0 }\n",
    );
    let module_functions = module_function_ids(&program, &program.modules()[0]);
    let [module_function] = module_functions.as_slice() else {
        panic!("the source module should present only its direct main declaration")
    };
    let module_function = function_with_id(&program, *module_function);
    let implementation_member = program
        .functions()
        .iter()
        .find(|function| function.id() != module_function.id())
        .expect("the implementation member should remain in the executable inventory");

    assert_eq!(function_name(&program, module_function), "main");
    assert_eq!(function_name(&program, implementation_member), "main");
    assert_eq!(module_function.linkage_stem(), "main");
    assert_ne!(implementation_member.linkage_stem(), "main");
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    display_name: &str,
    parameter_count: usize,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            function_name(program, function) == display_name
                && function.parameters().len() == parameter_count
        })
        .unwrap_or_else(|| {
            panic!("expected `{display_name}` with {parameter_count} lowered parameters")
        })
}

fn function_name<'program>(
    program: &'program GenericLIRProgram,
    function: &GenericLIRFunction,
) -> &'program str {
    let declaration = program
        .declaration(function.declaration())
        .expect("function declarations belong to their generic LIR program");
    program
        .binding(declaration.binding())
        .and_then(|binding| binding.name().text())
        .expect("source functions retain their written names")
}

fn function_with_id(program: &GenericLIRProgram, id: GenericLIRFunctionID) -> &GenericLIRFunction {
    program
        .function(id)
        .expect("a function ID published by this program should resolve")
}

fn module_function_ids(
    program: &GenericLIRProgram,
    module: &GenericLIRModule,
) -> Vec<GenericLIRFunctionID> {
    module
        .bindings()
        .iter()
        .filter_map(|binding| {
            let binding = program.binding(*binding)?;
            let declaration = program.declaration(binding.outermost_content())?;
            let GenericLIRDeclarationKind::Function(function) = declaration.kind() else {
                return None;
            };
            Some(function)
        })
        .collect()
}

fn function_call<'instruction>(
    program: &GenericLIRProgram,
    instruction: &'instruction GenericLIRInstruction,
) -> (
    GenericLIRFunctionReference,
    &'instruction [GenericLIRValueID],
) {
    let GenericLIRInstructionKind::Call {
        callable,
        arguments,
        ..
    } = instruction.kind()
    else {
        panic!("expected a direct generic-LIR call instruction")
    };
    let GenericLIRCallableReference::Function(function) = callable else {
        panic!("an ordinary source call should target a Lace function template")
    };
    let environment = program
        .environment(function.environment())
        .expect("ordinary call environments belong to their generic LIR program");
    assert!(
        matches!(
            environment.kind(),
            GenericLIRSubstitutionEnvironmentKind::Empty
        ),
        "ordinary direct calls carry the canonical empty substitution environment"
    );
    (*function, arguments)
}

fn returned_value(terminator: &GenericLIRTerminatorKind) -> GenericLIRValueID {
    match terminator {
        GenericLIRTerminatorKind::Return(value) => *value,
        GenericLIRTerminatorKind::Branch(_)
        | GenericLIRTerminatorKind::ConditionalBranch { .. }
        | GenericLIRTerminatorKind::SwitchEnum { .. }
        | GenericLIRTerminatorKind::Unreachable { .. }
        | GenericLIRTerminatorKind::Trap => {
            panic!("the straight-line call fixture should end by returning")
        }
    }
}

fn assert_int32_type(program: &GenericLIRProgram, type_: GenericLIRType) {
    let term = program
        .term(type_.term())
        .expect("function types belong to their generic LIR program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Int32
        ))
    ));
}

fn lower(text: &str) -> GenericLIRProgram {
    let module = parse_module(text);
    let checked = lace_sema::check_module(module.kernel_input(), module.module())
        .expect("the direct-call fixture should check");

    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free direct-call fixture should lower to generic LIR")
}

fn lower_modules(texts: &[&str]) -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let modules = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("direct-call-{index}.lace"), *text);
            parse_source(&sources, source_id)
        })
        .collect::<Vec<_>>();
    let inputs = modules
        .iter()
        .enumerate()
        .map(|(index, module)| ModuleSyntaxInput::new(index, module))
        .collect::<Vec<_>>();
    let checked = lace_sema::check_modules_with_scraps(
        KernelSyntaxInput::new(kernel.module()),
        &inputs,
        &[],
        &[],
    )
    .expect("the multi-module direct-call fixture should check");

    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free module fixture should lower to generic LIR")
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse("direct-call-lowering-contract.lace", text)
}

fn parse_source(sources: &SourceManager, source_id: lace_source::SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}
