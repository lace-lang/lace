//! Public contracts for payload-free enums through monomorphic LIR.
//!
//! Nominal enum identity, flattened case order, construction, and checked
//! best-match selection survive each backend-neutral phase without becoming a
//! physical tag. Generic lowering expands sparse HIR decisions against its
//! compiler-private complete case inventory. Planning and later LIRs retain
//! only reachable closed enum instances and mechanically re-home that complete
//! logical switch.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_ir::{
    dump_lir_program, dump_monomorphic_lir, dump_monomorphization_plan, dump_type_specialized_lir,
    lower_checked_program, monomorphize_lir, plan_monomorphic_specializations,
    GenericLIRDeclarationID, GenericLIREnumDefinition, GenericLIRInstructionKind,
    GenericLIRProgram, GenericLIRTerminatorKind, MonomorphicLIREnumDefinition,
    MonomorphicLIRInstructionKind, MonomorphicLIRProgram, MonomorphicLIRTerminatorKind,
    MonomorphicLIRType,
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
    let GenericLIRInstructionKind::ConstructEnumCase { case, .. } = construction.kind() else {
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
    let MonomorphicLIRInstructionKind::ConstructEnumCase { case, .. } = instruction.kind() else {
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
fn checked_best_match_switches_group_fallback_and_join_values_and_mutable_locals() {
    let lir = lower(
        "enum Direction { case North; case South; case East }\n\
         func relay(value: Int32) -> Int32 { return value }\n\
         func assign(value: Direction, initial: Int32) -> Int32 {\n\
             var result = initial\n\
             match value {\n\
             default: result = 20\n\
             case .South: result = 10\n\
             }\n\
             return result\n\
         }\n\
         func classify(value: Direction) -> Int32 {\n\
             return relay(match value {\n\
             default: 2\n\
             case .North: 1\n\
             })\n\
         }\n",
    );
    let direction = generic_enum_named(&lir, "Direction");

    let assign = generic_function_named(&lir, "assign");
    let GenericLIRTerminatorKind::SwitchEnum {
        scrutinee,
        case_groups,
    } = generic_entry_block(assign).terminator().kind()
    else {
        panic!("the statement match should end its entry block with a logical enum switch")
    };
    assert_eq!(*scrutinee, assign.parameters()[0].value());
    assert_eq!(
        case_groups
            .iter()
            .map(|group| group.cases()[0].ordinal())
            .collect::<Vec<_>>(),
        [0, 1],
        "switch groups are ordered by the ordinal of their first case",
    );
    assert_eq!(
        case_groups
            .iter()
            .find(|group| group.cases().iter().any(|case| case.ordinal() == 1))
            .expect("South has one switch group")
            .destination()
            .target(),
        block_named(assign, "match.0.arm.1").id(),
        "the later exact case remains better than the earlier fallback",
    );
    assert_eq!(
        case_groups
            .iter()
            .find(|group| group.cases().iter().any(|case| case.ordinal() == 0))
            .expect("fallback cases have one switch group")
            .destination()
            .target(),
        block_named(assign, "match.0.arm.0").id(),
    );
    assert_eq!(
        case_groups
            .iter()
            .find(|group| group.cases().iter().any(|case| case.ordinal() == 0))
            .expect("fallback cases have one switch group")
            .cases()
            .iter()
            .map(|case| case.ordinal())
            .collect::<Vec<_>>(),
        [0, 2],
        "interleaved fallback cases share one canonical group and source arm body",
    );
    let statement_join = block_named(assign, "match.0.join");
    assert_eq!(
        statement_join.parameters().len(),
        1,
        "different outer mutable-local versions receive one typed join parameter",
    );
    assert_eq!(
        assign
            .blocks()
            .iter()
            .filter(|block| {
                matches!(
                    block.terminator().kind(),
                    GenericLIRTerminatorKind::Branch(destination)
                        if destination.target() == statement_join.id()
                )
            })
            .count(),
        2,
        "the join has one predecessor per continuing body, not per enum case",
    );

    let classify = generic_function_named(&lir, "classify");
    let expression_switch = classify
        .blocks()
        .iter()
        .find_map(|block| match block.terminator().kind() {
            GenericLIRTerminatorKind::SwitchEnum { case_groups, .. } => Some(case_groups),
            _ => None,
        })
        .expect("the nested match expression should lower to one switch");
    assert_eq!(
        expression_switch
            .iter()
            .find(|group| group.cases().len() == 2)
            .expect("the expression fallback groups two cases")
            .destination()
            .target(),
        block_named(classify, "match.0.arm.0").id(),
        "the expression fallback is lowered once",
    );
    let expression_join = block_named(classify, "match.0.join");
    assert_eq!(
        expression_join.parameters().len(),
        1,
        "a continuing match expression joins its one result value",
    );
    assert!(
        expression_join
            .instructions()
            .iter()
            .any(|instruction| matches!(
                instruction.kind(),
                GenericLIRInstructionKind::Call { .. }
            )),
        "the enclosing call continues from the match-expression result join",
    );

    let dump = dump_lir_program(&lir);
    assert!(dump.contains("switch_enum %0"));
    assert!(dump.contains("case Direction.North ->"));
    assert!(dump.contains("case Direction.South | Direction.East ->"));
    assert!(!dump.contains("default ->"));
    assert_eq!(direction.cases().len(), 3);
}

#[test]
fn logical_switches_are_rehomed_by_planning_and_both_specialized_lirs() {
    let first_lir = lower(
        "enum Direction { case North; case South; case East }\n\
         func classify(value: Direction) -> Int32 {\n\
             return match value {\n\
             default: 2\n\
             case .North: 1\n\
             }\n\
         }\n",
    );
    let second_lir = lower(
        "enum Direction { case North; case South; case East }\n\
         func classify(value: Direction) -> Int32 {\n\
             return match value {\n\
             default: 2\n\
             case .North: 1\n\
             }\n\
         }\n",
    );
    let first_plan = plan_monomorphic_specializations(&first_lir)
        .expect("logical enum switches should close during planning");
    let second_plan = plan_monomorphic_specializations(&second_lir)
        .expect("repeated logical enum switches should also close");

    let first_plan_dump = dump_monomorphization_plan(&first_lir, &first_plan);
    assert!(first_plan_dump.contains("switch %0 -> Direction@enum<0>"));
    assert!(first_plan_dump.contains("case North"));
    assert!(first_plan_dump.contains("case South | East"));
    assert_eq!(
        first_plan_dump,
        dump_monomorphization_plan(&second_lir, &second_plan),
    );

    let specialized_dump = dump_type_specialized_lir(&first_lir, &first_plan);
    assert!(specialized_dump.contains("switch_enum %0"));
    assert!(specialized_dump.contains("case Direction@enum<0>.North ->"));
    assert!(specialized_dump.contains("case Direction@enum<0>.South | Direction@enum<0>.East ->"));

    let monomorphic = monomorphize_lir(&first_lir)
        .expect("logical enum switches should reach sealed monomorphic LIR");
    let direction = monomorphic_enum_named(&monomorphic, "Direction");
    let classify = monomorphic_function_named(&monomorphic, "classify");
    let switch = classify
        .blocks()
        .iter()
        .find_map(|block| match block.terminator().kind() {
            MonomorphicLIRTerminatorKind::SwitchEnum { case_groups, .. } => Some(case_groups),
            _ => None,
        })
        .expect("the sealed function should retain one logical enum switch");
    assert_eq!(
        switch
            .iter()
            .flat_map(|group| group.cases())
            .copied()
            .collect::<Vec<_>>(),
        direction
            .cases()
            .iter()
            .map(|case| case.id())
            .collect::<Vec<_>>(),
        "sealing re-homes the complete case inventory under the monomorphic enum owner",
    );
    assert_eq!(
        dump_monomorphic_lir(&monomorphic),
        dump_monomorphic_lir(
            &monomorphize_lir(&second_lir)
                .expect("repeated switch monomorphization should remain deterministic")
        ),
    );
}

#[test]
fn empty_enum_matches_end_without_fabricating_an_arm_or_result_value() {
    let lir = lower(
        "enum Empty {}\n\
         func absent() -> Empty { return absent() }\n\
         func impossible() -> Int32 { return match absent() {} }\n\
         func conditional() -> Int32 {\n\
             if match absent() {} { return 1 }\n\
         }\n\
         func looping() -> Int32 {\n\
             while match absent() {} {}\n\
         }\n\
         func take(value: Int32) -> Int32 { return value }\n\
         func argument() -> Int32 { return take(match absent() {}) }\n",
    );
    let impossible = generic_function_named(&lir, "impossible");
    assert_eq!(impossible.blocks().len(), 1);
    assert_eq!(
        generic_entry_block(impossible).instructions().len(),
        1,
        "the scrutinee call is evaluated exactly once",
    );
    assert!(matches!(
        generic_entry_block(impossible).instructions()[0].kind(),
        GenericLIRInstructionKind::Call { .. }
    ));
    assert!(matches!(
        generic_entry_block(impossible).terminator().kind(),
        GenericLIRTerminatorKind::Unreachable { .. }
    ));
    assert!(
        !dump_lir_program(&lir).contains("match.0.arm"),
        "an empty exhaustive match creates no arm or join block",
    );
    let conditional = generic_function_named(&lir, "conditional");
    assert_eq!(
        conditional.blocks().len(),
        1,
        "a diverging condition allocates no arm, fallback, or join",
    );
    assert!(matches!(
        generic_entry_block(conditional).terminator().kind(),
        GenericLIRTerminatorKind::Unreachable { .. }
    ));
    let looping = generic_function_named(&lir, "looping");
    assert_eq!(
        looping.blocks().len(),
        2,
        "a diverging loop condition keeps its header but allocates no body or exit",
    );
    assert!(looping.blocks().iter().all(|block| {
        !matches!(
            block.display_name(),
            Some(name) if name.ends_with(".body") || name.ends_with(".exit")
        )
    }));
    let argument = generic_function_named(&lir, "argument");
    assert_eq!(
        generic_entry_block(argument).instructions().len(),
        1,
        "a diverging argument suppresses its enclosing call",
    );
    assert!(matches!(
        generic_entry_block(argument).terminator().kind(),
        GenericLIRTerminatorKind::Unreachable { .. }
    ));

    let monomorphic =
        monomorphize_lir(&lir).expect("logical noncontinuation should survive monomorphization");
    let impossible = monomorphic_function_named(&monomorphic, "impossible");
    assert_eq!(impossible.blocks().len(), 1);
    assert!(matches!(
        monomorphic_entry_block(impossible).terminator().kind(),
        MonomorphicLIRTerminatorKind::Unreachable { .. }
    ));
    assert!(dump_monomorphic_lir(&monomorphic).contains("    unreachable"));
}

#[test]
fn implementation_member_matches_lower_through_the_same_logical_switch() {
    let lir = lower(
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
    let classify = generic_function_named(&lir, "classify");
    assert!(classify.blocks().iter().any(|block| matches!(
        block.terminator().kind(),
        GenericLIRTerminatorKind::SwitchEnum { case_groups, .. } if case_groups.len() == 2
    )));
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

fn block_named<'function>(
    function: &'function lace_ir::GenericLIRFunction,
    display_name: &str,
) -> &'function lace_ir::GenericLIRBlock {
    function
        .blocks()
        .iter()
        .find(|block| block.display_name() == Some(display_name))
        .unwrap_or_else(|| panic!("expected one generic-LIR block displayed as `{display_name}`"))
}

fn generic_entry_block(function: &lace_ir::GenericLIRFunction) -> &lace_ir::GenericLIRBlock {
    function
        .blocks()
        .iter()
        .find(|block| block.id() == function.entry_block_id())
        .expect("a published generic-LIR function resolves its entry block")
}

fn monomorphic_entry_block(
    function: &lace_ir::MonomorphicLIRFunction,
) -> &lace_ir::MonomorphicLIRBlock {
    function
        .blocks()
        .iter()
        .find(|block| block.id() == function.entry_block_id())
        .expect("a sealed monomorphic function resolves its entry block")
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
