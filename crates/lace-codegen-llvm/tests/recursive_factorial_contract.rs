//! End-to-end compiler contracts for ordinary recursive factorial.
//!
//! This test deliberately follows one source program across every typed
//! compiler boundary. Semantic HIR must bind the recursive name and the three
//! operator occurrences to exact declarations. Generic LIR, specialization
//! planning, the private type-specialized draft, and sealed monomorphic LIR
//! must then preserve those identities. LLVM finally calls the exact linkage
//! selected by monomorphization. The companion compiler fixture compiles and
//! links this same source, then observes process status `120`.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_ir::{
    dump_type_specialized_lir, lower_checked_program, monomorphize_lir,
    plan_monomorphic_specializations, GenericLIRCallableReference, GenericLIRFunction,
    GenericLIRFunctionID, GenericLIRFunctionReference, GenericLIRInstructionKind,
    GenericLIRProgram, MonomorphicLIRCallable, MonomorphicLIRFunction, MonomorphicLIRFunctionID,
    MonomorphicLIRInstructionKind, MonomorphicLIRProgram, PlannedCallable,
};
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, CheckedProgram, HIRCallExpression, HIRDeclaration,
    HIRExpression, HIRFunction, HIRStatement, KernelSyntaxInput, ModuleSyntaxInput,
    PreludeSyntaxInput, StandardOperatorRole, TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

const FACTORIAL_SOURCE: &str =
    include_str!("../../../tests/fixtures/compiler/executable/recursive-factorial.lace");

#[test]
fn recursive_factorial_preserves_exact_calls_through_native_lowering() {
    let checked = checked_factorial();
    assert_exact_factorial_hir(&checked);

    let generic = lower_checked_program(&checked)
        .expect("the struct-free factorial fixture should lower to generic LIR");
    let generic_factorial = generic_function_named(&generic, "factorial");
    let generic_main = generic_function_named(&generic, "main");
    let generic_roles = [
        generic_function_named(&generic, "<").id(),
        generic_function_named(&generic, "-").id(),
        generic_factorial.id(),
        generic_function_named(&generic, "*").id(),
    ];
    let factorial_calls = generic_function_calls(generic_factorial);
    assert_eq!(generic_call_templates(&factorial_calls), generic_roles);
    assert!(factorial_calls
        .iter()
        .all(|call| call.environment() == generic.empty_environment()));
    let main_calls = generic_function_calls(generic_main);
    assert_eq!(
        generic_call_templates(&main_calls),
        [generic_factorial.id()]
    );
    assert_eq!(main_calls[0].environment(), generic.empty_environment());

    // Planning reserves the concrete factorial instance before walking its
    // body. The recursive edge must therefore close over that same reserved
    // identity rather than request a second instance.
    let plan = plan_monomorphic_specializations(&generic)
        .expect("the finite factorial call graph should plan successfully");
    let factorial_instances = plan
        .instances()
        .iter()
        .filter(|instance| instance.key().template() == generic_factorial.id())
        .collect::<Vec<_>>();
    let [factorial_instance] = factorial_instances.as_slice() else {
        panic!("factorial should have exactly one planned instance, found {factorial_instances:#?}")
    };
    assert!(factorial_instance
        .calls()
        .iter()
        .any(|call| { call.target() == PlannedCallable::Function(factorial_instance.id()) }));

    // The private type-specialized draft has only a textual observation API.
    // Its exact linkage still gives a stronger contract than a display name:
    // the recursive body and `main` must both call the one linkage declared by
    // the materialized factorial instance.
    let specialized = dump_type_specialized_lir(&generic, &plan);
    let factorial_linkage = specialized_linkage(&specialized, "factorial");
    assert_eq!(
        specialized
            .matches(&format!("call {factorial_linkage}("))
            .count(),
        2,
        "the specialized recursive and entry edges should share one target:\n{specialized}"
    );

    let monomorphic = monomorphize_lir(&generic)
        .expect("the planned factorial graph should seal as monomorphic LIR");
    let factorial = monomorphic_function_named(&monomorphic, "factorial");
    let main = monomorphic_function_named(&monomorphic, "main");
    let monomorphic_roles = [
        monomorphic_function_named(&monomorphic, "<").id(),
        monomorphic_function_named(&monomorphic, "-").id(),
        factorial.id(),
        monomorphic_function_named(&monomorphic, "*").id(),
    ];
    assert_eq!(monomorphic_function_calls(factorial), monomorphic_roles);
    assert_eq!(monomorphic_function_calls(main), [factorial.id()]);

    let llvm = generate_llvm_ir(&monomorphic);
    let factorial_definition = llvm_function_definition(&llvm, factorial.linkage_name());
    let main_definition = llvm_function_definition(&llvm, main.linkage_name());
    let recursive_call = format!("call i32 @{}(", factorial.linkage_name());
    assert_eq!(factorial_definition.matches(&recursive_call).count(), 1);
    assert_eq!(main_definition.matches(&recursive_call).count(), 1);
    assert!(factorial_definition.contains("br i1"));
    assert!(llvm.contains("icmp slt i32"));
    assert!(llvm.contains("@llvm.ssub.with.overflow.i32"));
    assert!(llvm.contains("@llvm.smul.with.overflow.i32"));
    assert!(!generate_object(&monomorphic).is_empty());
}

/// Checks the source-level call graph before any lowering can reinterpret it.
fn assert_exact_factorial_hir(checked: &CheckedProgram) {
    let factorial = user_function_named(checked, "factorial");
    let main = user_function_named(checked, "main");
    let roles = checked
        .prelude()
        .expect("the standard prelude should be present")
        .roles()
        .standard_int32_operators();

    let [HIRStatement::Conditional(base_case), HIRStatement::Return(recursive_return)] =
        factorial.body().statements()
    else {
        panic!("factorial should contain one base-case conditional and one recursive return")
    };
    let [base_arm] = base_case.arms() else {
        panic!("factorial should contain one base-case arm")
    };
    assert!(base_case.else_block().is_none());
    assert_operator_call(expression_call(base_arm.condition()), roles.less_than());

    let product = expression_call(recursive_return.expression());
    assert_operator_call(product, roles.multiplication());
    let [_, recursive_operand] = product.arguments() else {
        panic!("standard multiplication should retain two operands")
    };
    let recursive_call = expression_call(recursive_operand.value());
    assert_eq!(recursive_call.callee(), factorial.declaration());
    assert_eq!(recursive_call.call_site().operator_declaration(), None);
    let [decrement_operand] = recursive_call.arguments() else {
        panic!("the recursive call should retain its decremented argument")
    };
    assert_operator_call(
        expression_call(decrement_operand.value()),
        roles.subtraction(),
    );

    let [HIRStatement::Return(main_return)] = main.body().statements() else {
        panic!("main should directly return factorial(5)")
    };
    assert_eq!(
        expression_call(main_return.expression()).callee(),
        factorial.declaration()
    );
}

fn assert_operator_call(call: &HIRCallExpression, role: StandardOperatorRole) {
    assert_eq!(call.callee(), role.function());
    assert_eq!(
        call.call_site().operator_declaration(),
        Some(role.operator())
    );
}

fn expression_call(expression: &HIRExpression) -> &HIRCallExpression {
    let HIRExpression::Call(call) = strip_identity_coercions(expression) else {
        panic!("the factorial expression should retain an ordinary direct call")
    };
    call
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        let TypeConvertibilityWitness::Identity(_) = coercion.witness() else {
            break;
        };
        expression = coercion.operand();
    }
    expression
}

fn generic_function_calls(function: &GenericLIRFunction) -> Vec<GenericLIRFunctionReference> {
    function
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter_map(|instruction| match instruction.kind() {
            GenericLIRInstructionKind::Call {
                callable: GenericLIRCallableReference::Function(target),
                ..
            } => Some(*target),
            GenericLIRInstructionKind::UnitConstant
            | GenericLIRInstructionKind::BooleanConstant(_)
            | GenericLIRInstructionKind::IntegerConstant(_)
            | GenericLIRInstructionKind::StringLiteral(_)
            | GenericLIRInstructionKind::StringCodeUnitCount { .. }
            | GenericLIRInstructionKind::StringCodeUnit { .. }
            | GenericLIRInstructionKind::ConstructTuple { .. }
            | GenericLIRInstructionKind::ConstructArray { .. }
            | GenericLIRInstructionKind::RepeatArray { .. }
            | GenericLIRInstructionKind::ArrayCount { .. }
            | GenericLIRInstructionKind::CheckArrayIndex { .. }
            | GenericLIRInstructionKind::SelectArrayElement { .. }
            | GenericLIRInstructionKind::UpdateArrayElements { .. }
            | GenericLIRInstructionKind::ProjectTupleElement { .. }
            | GenericLIRInstructionKind::UpdateTupleElement { .. }
            | GenericLIRInstructionKind::ConstructStruct { .. }
            | GenericLIRInstructionKind::ConstructEnumCase { .. }
            | GenericLIRInstructionKind::ProjectField { .. }
            | GenericLIRInstructionKind::UpdateField { .. }
            | GenericLIRInstructionKind::MaterializeCompileTimeTerm { .. } => None,
            GenericLIRInstructionKind::Call {
                callable: GenericLIRCallableReference::KernelIntrinsic(intrinsic),
                ..
            } => panic!(
                "ordinary `{}` source must call a prelude wrapper, not `{intrinsic:?}` directly",
                function.linkage_stem()
            ),
            GenericLIRInstructionKind::Call {
                callable:
                    GenericLIRCallableReference::ForeignFunction(_)
                    | GenericLIRCallableReference::CompilerOperation(_),
                ..
            }
            | GenericLIRInstructionKind::CheckForeignByteRegionBounds { .. }
            | GenericLIRInstructionKind::ForeignCall { .. } => panic!(
                "ordinary `{}` source must not contain an external call",
                function.linkage_stem()
            ),
        })
        .collect()
}

fn generic_call_templates(calls: &[GenericLIRFunctionReference]) -> Vec<GenericLIRFunctionID> {
    calls.iter().map(|call| call.template()).collect()
}

fn monomorphic_function_calls(function: &MonomorphicLIRFunction) -> Vec<MonomorphicLIRFunctionID> {
    function
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter_map(|instruction| match instruction.kind() {
            MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::Function(target),
                ..
            } => Some(*target),
            MonomorphicLIRInstructionKind::UnitConstant
            | MonomorphicLIRInstructionKind::BooleanConstant(_)
            | MonomorphicLIRInstructionKind::IntegerConstant(_)
            | MonomorphicLIRInstructionKind::StringLiteral(_)
            | MonomorphicLIRInstructionKind::StringCodeUnitCount { .. }
            | MonomorphicLIRInstructionKind::StringCodeUnit { .. }
            | MonomorphicLIRInstructionKind::ConstructTuple { .. }
            | MonomorphicLIRInstructionKind::ConstructArray { .. }
            | MonomorphicLIRInstructionKind::RepeatArray { .. }
            | MonomorphicLIRInstructionKind::ArrayCount { .. }
            | MonomorphicLIRInstructionKind::CheckArrayIndex { .. }
            | MonomorphicLIRInstructionKind::SelectArrayElement { .. }
            | MonomorphicLIRInstructionKind::UpdateArrayElements { .. }
            | MonomorphicLIRInstructionKind::ProjectTupleElement { .. }
            | MonomorphicLIRInstructionKind::UpdateTupleElement { .. }
            | MonomorphicLIRInstructionKind::ConstructStruct { .. }
            | MonomorphicLIRInstructionKind::ConstructEnumCase { .. }
            | MonomorphicLIRInstructionKind::ProjectField { .. }
            | MonomorphicLIRInstructionKind::UpdateField { .. } => None,
            MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::KernelIntrinsic(intrinsic),
                ..
            } => panic!(
                "ordinary `{}` source must call a prelude wrapper, not `{intrinsic:?}` directly",
                function.display_name()
            ),
            MonomorphicLIRInstructionKind::Call {
                callable:
                    MonomorphicLIRCallable::ForeignFunction(_)
                    | MonomorphicLIRCallable::CompilerOperation(_),
                ..
            }
            | MonomorphicLIRInstructionKind::CheckForeignByteRegionBounds { .. }
            | MonomorphicLIRInstructionKind::ForeignCall { .. } => panic!(
                "ordinary `{}` source must not contain an external call",
                function.display_name()
            ),
        })
        .collect()
}

fn checked_factorial() -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let prelude_source = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_source = sources.add_source("recursive-factorial.lace", FACTORIAL_SOURCE);
    let prelude = parse_module(&sources, prelude_source);
    let user = parse_module(&sources, user_source);
    check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("ordinary recursive factorial should pass semantic checking")
}

fn parse_module(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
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

fn user_function_named<'program>(
    checked: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    checked
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected one user HIR function named `{name}`"))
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
        .unwrap_or_else(|| panic!("expected one generic LIR function named `{name}`"))
}

fn monomorphic_function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == name)
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one monomorphic LIR function named `{name}`, found {matching:#?}")
    };
    function
}

fn specialized_linkage<'dump>(dump: &'dump str, name: &str) -> &'dump str {
    let prefix = format!("function {name} [linkage: ");
    let matching = dump
        .lines()
        .filter_map(|line| line.strip_prefix(&prefix))
        .filter_map(|suffix| suffix.split_once(']').map(|(linkage, _)| linkage))
        .collect::<Vec<_>>();
    let [linkage] = matching.as_slice() else {
        panic!("expected one specialized linkage for `{name}`:\n{dump}")
    };
    linkage
}

fn generate_llvm_ir(program: &MonomorphicLIRProgram) -> String {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::TextualLLVMIR)
        .expect("recursive factorial should generate textual LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        unreachable!("LLVM IR target artifact request returned object code")
    };
    llvm
}

fn generate_object(program: &MonomorphicLIRProgram) -> Vec<u8> {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::ObjectCode)
        .expect("recursive factorial should generate a host object");
    let TargetArtifact::ObjectCode(object) = artifact else {
        unreachable!("object target artifact request returned LLVM IR")
    };
    object
}

/// Returns one complete LLVM definition without relying on emission order.
fn llvm_function_definition<'module>(module: &'module str, linkage: &str) -> &'module str {
    let signature = "define ";
    let definition_start = module
        .lines()
        .scan(0, |offset, line| {
            let start = *offset;
            *offset += line.len() + 1;
            Some((start, line))
        })
        .find_map(|(offset, line)| {
            (line.starts_with(signature) && line.contains(&format!("@{linkage}(")))
                .then_some(offset)
        })
        .unwrap_or_else(|| panic!("LLVM should define `{linkage}`:\n{module}"));
    let definition_end = module[definition_start..]
        .find("\n}\n")
        .map(|relative| definition_start + relative + "\n}\n".len())
        .unwrap_or(module.len());
    &module[definition_start..definition_end]
}
