//! Public contracts for payload-free enums through monomorphic LIR.
//!
//! Nominal enum identity and flattened case order survive each backend-neutral
//! phase without becoming a physical tag. Generic LIR retains the complete
//! checked definition inventory; planning and later LIRs retain only reachable
//! closed enum instances. Direct construction has no payload operands and
//! produces exactly its case owner's nominal type.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_ir::{
    dump_lir_program, dump_monomorphic_lir, dump_monomorphization_plan, dump_type_specialized_lir,
    lower_checked_program, monomorphize_lir, plan_monomorphic_specializations,
    GenericLIRDeclarationID, GenericLIREnumDefinition, GenericLIRInstructionKind,
    GenericLIRProgram, MonomorphicLIREnumDefinition, MonomorphicLIRInstructionKind,
    MonomorphicLIRProgram, MonomorphicLIRType,
};
use lace_literate::DocumentCodeBlock;
use lace_sema::{
    check_module, check_modules_with_scrap_input, CheckedProgram, KernelSyntaxInput,
    ModuleSyntaxInput, ParsedScrapSyntaxInput,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{
    parse_resolved_enum_body_scrap_reference, DeclarationSyntax, EnumBodyElementSyntax,
};

const ENUM_FIXTURE: &str = "enum Direction { case North; case South }\n\
     enum Binary { case North; case South }\n\
     enum Empty {}\n\
     enum Unused { case Only }\n\
     struct Holder { let direction: Direction }\n\
     func north() -> Direction { return Direction.North() }\n\
     func south() -> Direction { return Direction.South() }\n\
     func binary() -> Binary { return Binary.North() }\n\
     func relay(value: Direction) -> Direction { return value }\n\
     func consume(value: Holder, impossible: Empty) -> Unit { return () }\n";

#[test]
fn generic_definitions_and_construction_preserve_nominal_case_identity() {
    let lir = lower(ENUM_FIXTURE);
    let direction = generic_enum_named(&lir, "Direction");
    let binary = generic_enum_named(&lir, "Binary");
    let empty = generic_enum_named(&lir, "Empty");

    assert_eq!(lir.enum_definitions().len(), 4);
    assert_eq!(lir.modules()[0].enums().len(), 4);
    assert_eq!(
        direction
            .cases()
            .iter()
            .map(|case| (case.id().ordinal(), case.name()))
            .collect::<Vec<_>>(),
        [(0, "North"), (1, "South")],
    );
    assert!(empty.cases().is_empty());
    assert_ne!(direction.id(), binary.id());
    assert_ne!(direction.cases()[0].id(), binary.cases()[0].id());
    assert_ne!(direction.type_(), binary.type_());

    let north = generic_function_named(&lir, "north");
    let construction = north.blocks()[0]
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::ConstructEnumCase { .. }
            )
        })
        .expect("north should contain one enum-case construction");
    let GenericLIRInstructionKind::ConstructEnumCase { case } = construction.kind() else {
        unreachable!("the search selected enum construction")
    };
    assert_eq!(*case, direction.cases()[0].id());
    assert_eq!(construction.result_type(), direction.type_());
    let dump = dump_lir_program(&lir);
    assert!(dump.contains("enum Direction"));
    assert!(dump.contains("case North"));
    assert!(dump.contains("case South"));
    assert!(dump_lir_program(&lir).contains("construct case Direction.North : Direction"));
}

#[test]
fn generic_cases_preserve_scrap_flattening_order_and_leaf_provenance() {
    let texts = [
        "enum Direction {\n\
             case North\n\
             <<middle>>\n\
             case West\n\
         }\n",
        "<<middle>>=\n\
         case South\n\
         case East\n",
    ];
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("enum-lir-scrap-{index}.lace"), *text);
            let source = sources.source(source_id).expect("test source should exist");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the complete scrap block should form a source span");
            lace_lex::lex_code_block(source, span).expect("the scrap block should lex")
        })
        .collect::<Vec<_>>();
    let chunks = lexed
        .iter()
        .map(lace_literate::chunk_code_block)
        .collect::<Vec<_>>();
    let graph = lace_literate::resolve_scraps_in_document(
        lexed
            .iter()
            .zip(&chunks)
            .map(|(code, chunks)| DocumentCodeBlock::new(code, chunks)),
    )
    .expect("the enum-body scrap should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the first block should contain the source module"),
    )
    .expect("the enum source module should parse");
    let [DeclarationSyntax::Enum(enumeration)] = module.declarations() else {
        panic!("the module should contain exactly one enum")
    };
    let [EnumBodyElementSyntax::Case(_), EnumBodyElementSyntax::ScrapReference(reference), EnumBodyElementSyntax::Case(_)] =
        enumeration.body().elements()
    else {
        panic!("the enum should retain direct cases around one scrap reference")
    };
    let scrap = parse_resolved_enum_body_scrap_reference(&lexed, &graph, 0, reference)
        .expect("the enum-body scrap definition should parse");
    let scrap_references = [scrap];
    let modules = [ModuleSyntaxInput::new(0, &module)];
    let checked = check_modules_with_scrap_input(
        KernelSyntaxInput::new(kernel.module()),
        &modules,
        ParsedScrapSyntaxInput::empty().with_enum_body_references(&scrap_references),
    )
    .expect("the expanded enum should pass semantic analysis");
    let lir = lower_checked_program(&checked)
        .expect("scrap-expanded payload-free cases should lower to generic LIR");
    let direction = generic_enum_named(&lir, "Direction");

    assert_eq!(
        direction
            .cases()
            .iter()
            .map(|case| (case.id().ordinal(), case.name()))
            .collect::<Vec<_>>(),
        [(0, "North"), (1, "South"), (2, "East"), (3, "West")],
    );
    assert_eq!(
        direction.cases()[0].source_span().source_id(),
        direction.cases()[3].source_span().source_id(),
        "direct cases retain their module-block provenance",
    );
    assert_eq!(
        direction.cases()[1].source_span().source_id(),
        direction.cases()[2].source_span().source_id(),
        "scrap cases retain their definition-block provenance",
    );
    assert_ne!(
        direction.cases()[0].source_span().source_id(),
        direction.cases()[1].source_span().source_id(),
        "lowering must not rewrite scrap cases into the enum declaration span",
    );
}

#[test]
fn planning_and_monomorphization_keep_only_reachable_enum_instances() {
    let first_lir = lower(ENUM_FIXTURE);
    let plan = plan_monomorphic_specializations(&first_lir)
        .expect("payload-free enum types should close during specialization planning");
    assert_eq!(
        plan.enum_instances().len(),
        3,
        "Direction, Binary, and parameter-reachable Empty are planned; Unused is inert",
    );
    assert!(plan
        .enum_instances()
        .iter()
        .any(|instance| instance.cases().is_empty()));
    let direction = generic_enum_named(&first_lir, "Direction");
    assert_eq!(
        plan.enum_instances()
            .iter()
            .filter(|instance| instance.key().source() == direction.id())
            .count(),
        1,
        "repeated signature, construction, and struct-field uses share one enum instance",
    );

    let first = monomorphize_lir(&first_lir)
        .expect("payload-free enum construction should reach monomorphic LIR");
    let second_lir = lower(ENUM_FIXTURE);
    let second_plan = plan_monomorphic_specializations(&second_lir)
        .expect("repeated payload-free enum planning should succeed");
    assert_eq!(
        dump_monomorphization_plan(&first_lir, &plan),
        dump_monomorphization_plan(&second_lir, &second_plan),
        "planned enum inventories and construction closures are deterministic",
    );
    assert_eq!(
        dump_type_specialized_lir(&first_lir, &plan),
        dump_type_specialized_lir(&second_lir, &second_plan),
        "type-specialized enum identities and construction are deterministic",
    );
    let second =
        monomorphize_lir(&second_lir).expect("repeated enum monomorphization should also succeed");
    assert_eq!(dump_monomorphic_lir(&first), dump_monomorphic_lir(&second));
    assert_eq!(first.enum_definitions().len(), 3);
    assert!(first
        .enum_definitions()
        .iter()
        .all(|definition| definition.display_name() != "Unused"));

    let direction = monomorphic_enum_named(&first, "Direction");
    let binary = monomorphic_enum_named(&first, "Binary");
    let empty = monomorphic_enum_named(&first, "Empty");
    assert_ne!(direction.id(), binary.id());
    assert_ne!(direction.cases()[0].id(), binary.cases()[0].id());
    assert!(empty.cases().is_empty());

    let north = monomorphic_function_named(&first, "north");
    let instruction = north.blocks()[0]
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::ConstructEnumCase { .. }
            )
        })
        .expect("north should retain one sealed enum construction");
    let MonomorphicLIRInstructionKind::ConstructEnumCase { case } = instruction.kind() else {
        unreachable!("the search selected enum construction")
    };
    assert_eq!(*case, direction.cases()[0].id());
    assert_eq!(
        instruction.result_type(),
        MonomorphicLIRType::Enum(direction.id())
    );

    let dump = dump_monomorphic_lir(&first);
    assert!(dump.contains("enum Direction@enum<0>\n  case North@case<0>\n  case South@case<1>"));
    assert!(dump.contains("construct case Direction@enum<0>.North : Direction@enum<0>"));
    let plan_dump = dump_monomorphization_plan(&first_lir, &plan);
    assert!(plan_dump.contains("enum Direction@enum<0> [type: Direction]"));
    assert!(plan_dump.contains("construct %0 -> Direction@enum<0>.North"));
    let specialized_dump = dump_type_specialized_lir(&first_lir, &plan);
    assert!(specialized_dump.contains("enum Direction@enum<0> [type: Direction]"));
    assert!(specialized_dump.contains("construct case Direction@enum<0>.North : Direction"));
}

#[test]
fn match_readiness_is_specific_and_recursive() {
    let checked = checked_program(
        "enum Direction { case North; case South }\n\
         func choose(value: Direction) -> Int32 {\n\
             return match value {\n\
                 case .North: 1\n\
                 case .South: 2\n\
             }\n\
         }\n",
    );
    let error =
        lower_checked_program(&checked).expect_err("match control flow remains beyond generic LIR");

    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "generic LIR does not lower enum matches yet",
    );
}

#[test]
fn match_readiness_includes_implementation_member_bodies() {
    let checked = checked_program(
        "enum Direction { case North; case South }\n\
         implement Direction {\n\
             func classify(this) -> Int32 {\n\
                 return match this {\n\
                     case .North: 1\n\
                     case .South: 2\n\
                 }\n\
             }\n\
         }\n",
    );
    let error = lower_checked_program(&checked)
        .expect_err("an implementation member match must not escape generic-LIR readiness");

    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "generic LIR does not lower enum matches yet",
    );
}

fn generic_enum_named<'program>(
    lir: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIREnumDefinition {
    lir.enum_definitions()
        .iter()
        .find(|definition| declaration_name(lir, definition.declaration()) == name)
        .unwrap_or_else(|| panic!("generic LIR should contain enum `{name}`"))
}

fn generic_function_named<'program>(
    lir: &'program GenericLIRProgram,
    name: &str,
) -> &'program lace_ir::GenericLIRFunction {
    lir.functions()
        .iter()
        .find(|function| declaration_name(lir, function.declaration()) == name)
        .unwrap_or_else(|| panic!("generic LIR should contain function `{name}`"))
}

fn declaration_name(lir: &GenericLIRProgram, declaration: GenericLIRDeclarationID) -> &str {
    let declaration = lir
        .declaration(declaration)
        .expect("the declaration should belong to the generic-LIR program");
    lir.binding(declaration.binding())
        .expect("the declaration's binding should belong to the program")
        .name()
        .text()
        .expect("fixture declarations have written names")
}

fn monomorphic_enum_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIREnumDefinition {
    program
        .enum_definitions()
        .iter()
        .find(|definition| definition.display_name() == name)
        .unwrap_or_else(|| panic!("expected one reachable enum named `{name}`"))
}

fn monomorphic_function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program lace_ir::MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == name)
        .unwrap_or_else(|| panic!("expected one monomorphic function named `{name}`"))
}

fn lower(text: &str) -> GenericLIRProgram {
    let checked = checked_program(text);
    lower_checked_program(&checked).expect("payload-free enum fixture should reach generic LIR")
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse("enum-lir-contract.lace", text);
    check_module(module.kernel_input(), module.module())
        .expect("the payload-free enum fixture should pass semantic analysis")
}
