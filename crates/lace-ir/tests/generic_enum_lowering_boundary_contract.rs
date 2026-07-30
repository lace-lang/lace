//! Public Generic-LIR contracts for parametric nominal sums.
//!
//! A generic enum contributes one source-owned template: its Generic telescope,
//! enum identity, cases, payload slots, and rigid payload types cross the
//! checked-HIR boundary exactly once. Runtime values name exact applications
//! of that template through their ordinary Generic-LIR types. This keeps source
//! identity stable while publication validates application-specific case
//! pruning from each SSA type. Physical representation remains a later-phase
//! responsibility.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_ir::{
    dump_lir_program, lower_checked_program, GenericLIRCompileTimeTermKind,
    GenericLIRDeclarationKind, GenericLIRInstructionKind, GenericLIRProgram,
    GenericLIRTerminatorKind,
};
use lace_sema::{check_module, CheckedProgram};

const RESULT_SOURCE: &str = "enum Result<Value, Error> {\n\
                                 case Success(Value)\n\
                                 case Failure(Error)\n\
                             }\n\
                             enum Impossible {}\n\
                             func success() -> Result<Int32, Bool> {\n\
                                 return Result<Int32, Bool>.Success(7)\n\
                             }\n\
                             func classify(value: Result<Int32, Impossible>) -> Int32 {\n\
                                 return match value {\n\
                                 case .Success(let result): result\n\
                                 }\n\
                             }\n";

const EXPANDING_RECURSION_SOURCE: &str = "enum Impossible {}\n\
                                         enum Expand<Value> {\n\
                                             case Stop\n\
                                             case Next(Expand<(Value, Unit)>)\n\
                                             case Never(Impossible)\n\
                                         }\n\
                                         func make(value: Expand<(Int32, Unit)>) -> Expand<Int32> {\n\
                                             return Expand<Int32>.Next(value)\n\
                                         }\n\
                                         func classify(value: Expand<Int32>) -> Int32 {\n\
                                             return match value {\n\
                                             case .Stop: 0\n\
                                             case .Next(_): 1\n\
                                             }\n\
                                         }\n";

#[test]
fn generic_enum_templates_and_exact_applications_publish_once() {
    let lir = lower(RESULT_SOURCE);
    let result = enum_named(&lir, "Result");
    let declaration = lir
        .declaration(result.declaration())
        .expect("the Result declaration should belong to the published program");
    let generic_declaration = declaration
        .outer_content()
        .expect("Result should retain its Generic wrapper");
    let generic = match lir
        .declaration(generic_declaration)
        .expect("the Result Generic declaration should resolve")
        .kind()
    {
        GenericLIRDeclarationKind::Generic(generic) => lir
            .generic(generic)
            .expect("the Result Generic telescope should resolve"),
        other => panic!("Result should be wrapped by Generic, found {other:?}"),
    };

    assert_eq!(generic.binders().len(), 2);
    assert_eq!(generic.inner_declaration(), result.declaration());
    for (case, expected_binder) in result.cases().iter().zip(generic.binders()) {
        let payload_type = case.payload()[0].declared_type();
        assert!(
            matches!(
                lir.term(payload_type.term())
                    .expect("a payload type should belong to its program")
                    .kind(),
                GenericLIRCompileTimeTermKind::Binder(reference)
                    if reference.binder() == *expected_binder
            ),
            "the one source case inventory retains rigid payload terms",
        );
    }
    assert_eq!(
        result.runtime_possible_cases(),
        [result.cases()[0].id(), result.cases()[1].id()],
        "a parametric template conservatively retains every case not disproved for all applications",
    );

    let success = function_named(&lir, "success");
    let construction = success.blocks()[0]
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::ConstructEnumCase { .. }
            )
        })
        .expect("success should contain one enum construction");
    assert_eq!(
        render_type(&lir, construction.result_type()),
        "Result<Int32, Bool>",
        "the constructed SSA value retains its exact enum application",
    );

    let classify = function_named(&lir, "classify");
    let switch = classify
        .blocks()
        .iter()
        .find_map(|block| match block.terminator().kind() {
            GenericLIRTerminatorKind::SwitchEnum {
                scrutinee,
                case_groups,
            } => Some((*scrutinee, case_groups)),
            _ => None,
        })
        .expect("classify should retain one logical enum switch");
    assert_eq!(
        render_type(&lir, classify.parameters()[0].type_()),
        "Result<Int32, Impossible>",
    );
    assert_eq!(
        switch
            .1
            .iter()
            .flat_map(|group| group.cases())
            .copied()
            .collect::<Vec<_>>(),
        [result.cases()[0].id()],
        "the exact scrutinee application excludes its impossible Failure case",
    );

    let dump = dump_lir_program(&lir);
    assert!(dump.contains("enum Result<Value: Type, Error: Type> [type: Result<Value, Error>]"));
    assert!(dump.contains("case Success(Value) [runtime: conservatively possible]"));
    assert!(dump.contains("case Failure(Error) [runtime: conservatively possible]"));
    assert!(dump.contains("construct case Result.Success(%0) : Result<Int32, Bool>"));
}

#[test]
fn fully_impossible_applications_end_statement_and_expression_matches() {
    let lir = lower(
        "enum Result<Value, Error> {\n\
             case Success(Value)\n\
             case Failure(Error)\n\
         }\n\
         enum Impossible {}\n\
         func absurd_statement(value: Result<Impossible, Impossible>) -> Int32 {\n\
             match value {}\n\
         }\n\
         func absurd_expression(value: Result<Impossible, Impossible>) -> Int32 {\n\
             return match value {}\n\
         }\n",
    );

    for name in ["absurd_statement", "absurd_expression"] {
        let function = function_named(&lir, name);
        let [entry] = function.blocks() else {
            panic!("an empty match needs only the entry block");
        };
        assert_eq!(entry.id(), function.entry_block_id());
        assert!(
            matches!(
                entry.terminator().kind(),
                GenericLIRTerminatorKind::Unreachable { source }
                    if *source == function.parameters()[0].value()
            ),
            "the exact generic enum parameter is the uninhabited evidence for `{name}`",
        );
    }
}

#[test]
fn expanding_recursive_applications_terminate_at_a_conservative_publication_boundary() {
    let lir = lower(EXPANDING_RECURSION_SOURCE);
    let make = function_named(&lir, "make");
    let construction = make.blocks()[0]
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::ConstructEnumCase { .. }
            )
        })
        .expect("make should retain its exact recursive enum construction");
    let classify = function_named(&lir, "classify");
    let case_count = classify
        .blocks()
        .iter()
        .find_map(|block| match block.terminator().kind() {
            GenericLIRTerminatorKind::SwitchEnum { case_groups, .. } => Some(
                case_groups
                    .iter()
                    .map(|group| group.cases().len())
                    .sum::<usize>(),
            ),
            _ => None,
        })
        .expect("the expanding recursive application should retain a logical switch");
    assert_eq!(
        case_count, 2,
        "the changing recurrence remains possible without masking its impossible sibling",
    );
    assert_eq!(
        render_type(&lir, construction.result_type()),
        "Expand<Int32>",
        "exact recursive construction keeps the application selected at its source site",
    );
}

fn lower(text: &str) -> GenericLIRProgram {
    let checked = checked_program(text);
    lower_checked_program(&checked)
        .expect("generic enum templates and exact applications should publish Generic LIR")
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect("the generic enum lowering-boundary fixture should pass semantic checking")
}

fn enum_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program lace_ir::GenericLIREnumDefinition {
    program
        .enum_definitions()
        .iter()
        .find(|definition| declaration_name(program, definition.declaration()) == name)
        .unwrap_or_else(|| panic!("expected enum `{name}`"))
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program lace_ir::GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| declaration_name(program, function.declaration()) == name)
        .unwrap_or_else(|| panic!("expected function `{name}`"))
}

fn declaration_name(
    program: &GenericLIRProgram,
    declaration: lace_ir::GenericLIRDeclarationID,
) -> &str {
    let declaration = program
        .declaration(declaration)
        .expect("a presented declaration should belong to its program");
    program
        .binding(declaration.binding())
        .expect("a presented declaration should resolve its binding")
        .name()
        .text()
        .expect("the fixture declaration should be named")
}

fn render_type(program: &GenericLIRProgram, type_: lace_ir::GenericLIRType) -> String {
    render_type_term(program, type_.term())
}

fn render_type_term(
    program: &GenericLIRProgram,
    term_id: lace_ir::GenericLIRCompileTimeTermID,
) -> String {
    let term = program
        .term(term_id)
        .expect("the rendered type should belong to its program");
    match term.kind() {
        GenericLIRCompileTimeTermKind::Concrete(value) => match value {
            lace_ir::GenericLIRConcreteValue::BuiltinType(
                lace_ir::GenericLIRBuiltinType::Int32,
            ) => "Int32".to_owned(),
            lace_ir::GenericLIRConcreteValue::BuiltinType(lace_ir::GenericLIRBuiltinType::Bool) => {
                "Bool".to_owned()
            }
            lace_ir::GenericLIRConcreteValue::NominalEnumType(enumeration) => declaration_name(
                program,
                program
                    .enum_definition(*enumeration)
                    .expect("a nominal enum term should resolve")
                    .declaration(),
            )
            .to_owned(),
            other => panic!("unexpected fixture type {other:?}"),
        },
        GenericLIRCompileTimeTermKind::Specialization { arguments, .. } => {
            let GenericLIRCompileTimeTermKind::Specialization { declaration, .. } = term.kind()
            else {
                unreachable!("the match arm established a specialization")
            };
            let name = declaration_name(program, declaration.declaration());
            let arguments = arguments
                .iter()
                .map(|argument| render_type_term(program, *argument))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{name}<{arguments}>")
        }
        other => panic!("unexpected fixture type form {other:?}"),
    }
}
