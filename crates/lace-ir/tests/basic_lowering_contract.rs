//! Basic public contracts at the checked-HIR to generic-LIR boundary.
//!
//! These tests retain the non-generic behavioral core while observing only the
//! program-owned generic representation. Private constructors and phase-
//! invariant panics remain implementation details rather than integration API.

use lace_frontend_test_support::ParsedPlainModule;
use lace_ir::{
    dump_lir_program, GenericLIRBuiltinType, GenericLIRCompileTimeTermKind,
    GenericLIRConcreteValue, GenericLIRDeclarationKind, GenericLIRFunction,
    GenericLIRInstructionKind, GenericLIRProgram, GenericLIRTerminatorKind, GenericLIRType,
};
use lace_literate::DocumentCodeBlock;
use lace_sema::{check_module, check_module_with_scraps, CheckedProgram, KernelSyntaxInput};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{
    DeclarationSyntax, ModuleSyntax, ParsedDeclarationScrapReference,
    ParsedStatementScrapReference, StatementSyntax,
};

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};

#[test]
fn lowers_a_constant_return_and_dumps_the_public_tree() {
    let program = lower("func main() -> Int32\n{\n    return 0\n}\n");
    let function = only_function(&program);

    assert_eq!(function_name(&program, function), "main");
    assert_eq!(function.linkage_stem(), "main");
    assert!(function.parameters().is_empty());
    assert_int32_type(&program, function.return_type());
    let [block] = function.blocks() else {
        panic!("main should lower to one entry block")
    };
    assert_eq!(function.entry_block_id(), block.id());
    assert_eq!(block.display_name(), Some("entry"));
    assert!(block.parameters().is_empty());
    let [instruction] = block.instructions() else {
        panic!("return zero should lower to one integer constant")
    };
    let GenericLIRInstructionKind::IntegerConstant(value) = instruction.kind() else {
        panic!("return zero should lower to an integer constant")
    };
    assert_eq!(*value, 0);
    assert_eq!(instruction.result().index(), 0);
    assert_int32_type(&program, instruction.result_type());
    assert_eq!(returned_value(block), instruction.result());
    assert_eq!(
        dump_lir_program(&program),
        "module\n  function main -> Int32\n    block block<0>() [entry] [display: entry]\n      %0 = integer 0 : Int32\n      return %0\n"
    );
}

#[test]
fn lowers_normative_integer_spellings_from_their_decoded_hir_values() {
    for (spelling, expected) in [
        ("1_000_000", 1_000_000),
        ("0x7FFF_FFFF", i128::from(i32::MAX)),
        ("0b1010_0101", 165),
    ] {
        let program = lower(&format!(
            "func decoded() -> Int32 {{ return {spelling} }}\n"
        ));
        let function = only_function(&program);
        let [block] = function.blocks() else {
            panic!("{spelling} should lower to one entry block");
        };
        let [instruction] = block.instructions() else {
            panic!("{spelling} should lower to one integer constant");
        };
        let GenericLIRInstructionKind::IntegerConstant(value) = instruction.kind() else {
            panic!("{spelling} should retain its decoded integer value");
        };

        assert_eq!(*value, expected);
    }
}

#[test]
fn parameter_references_reuse_their_signature_value() {
    let program = lower(
        "func identity(value: Int32) -> Int32\n\
         {\n\
             return value\n\
         }\n",
    );
    let function = only_function(&program);
    let [parameter] = function.parameters() else {
        panic!("identity should retain one positional parameter")
    };
    let [block] = function.blocks() else {
        panic!("identity should lower to one entry block")
    };

    assert_eq!(declaration_name(&program, parameter.declaration()), "value");
    assert_eq!(parameter.value().index(), 0);
    assert_int32_type(&program, parameter.type_());
    assert!(block.instructions().is_empty());
    assert_eq!(returned_value(block), parameter.value());
}

#[test]
fn statement_scrap_definitions_expand_into_the_entry_block() {
    let checked = checked_program_with_scraps(
        "func main() -> Int32\n\
         {\n\
             <<program body>>\n\
         }\n\
         <<program body>>=\n\
             return 0\n",
    );
    let program = lace_ir::lower_checked_program(&checked)
        .expect("the struct-free basic fixture should lower to generic LIR");
    let function = only_function(&program);
    let [block] = function.blocks() else {
        panic!("expanded statement scraps should produce one entry block")
    };

    assert_eq!(block.instructions().len(), 1);
    assert_eq!(returned_value(block), block.instructions()[0].result());
}

#[test]
fn assignment_inside_a_statement_scrap_updates_its_surrounding_local_version() {
    let checked = checked_program_with_scraps(
        "func replace(first: Int32, second: Int32) -> Int32 {\n\
             var current = first\n\
             <<replacement>>\n\
             return current\n\
         }\n\
         <<replacement>>=\n\
             current = second\n",
    );
    let program = lace_ir::lower_checked_program(&checked)
        .expect("the struct-free assignment fixture should lower to generic LIR");
    let function = only_function(&program);
    let [_, replacement] = function.parameters() else {
        panic!("replace should retain both source parameters");
    };
    let [block] = function.blocks() else {
        panic!("the expanded straight-line body should have one block");
    };

    assert!(
        block.instructions().is_empty(),
        "the scrap assignment should remain a pure SSA environment update"
    );
    assert_eq!(returned_value(block), replacement.value());
}

// Generic LIR represents `Int` explicitly; rejecting that concrete type is now
// an LLVM ordinary-subset capability rather than a HIR-to-LIR contract. The
// corresponding backend test belongs to `lace-codegen-llvm`, so no obsolete
// lowering rejection is reproduced here.

fn only_function(program: &GenericLIRProgram) -> &GenericLIRFunction {
    let [module] = program.modules() else {
        panic!("one checked source module should lower to one generic LIR module")
    };
    let [binding_id] = module.bindings() else {
        panic!("the module should retain one top-level function binding")
    };
    let binding = program
        .binding(*binding_id)
        .expect("module bindings belong to their generic LIR program");
    let declaration = program
        .declaration(binding.outermost_content())
        .expect("a binding's outer content belongs to its generic LIR program");
    let GenericLIRDeclarationKind::Function(function) = declaration.kind() else {
        panic!("the ordinary source declaration should lower as a function template")
    };
    program
        .function(function)
        .expect("function content should resolve its program-owned template")
}

fn function_name<'program>(
    program: &'program GenericLIRProgram,
    function: &GenericLIRFunction,
) -> &'program str {
    declaration_name(program, function.declaration())
}

fn declaration_name(
    program: &GenericLIRProgram,
    declaration: lace_ir::GenericLIRDeclarationID,
) -> &str {
    let declaration = program
        .declaration(declaration)
        .expect("declaration IDs belong to their generic LIR program");
    program
        .binding(declaration.binding())
        .and_then(|binding| binding.name().text())
        .expect("source declarations retain their written names")
}

fn assert_int32_type(program: &GenericLIRProgram, type_: GenericLIRType) {
    let term = program
        .term(type_.term())
        .expect("generic LIR types resolve their program-owned terms");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Int32
        ))
    ));
}

fn returned_value(block: &lace_ir::GenericLIRBlock) -> lace_ir::GenericLIRValueID {
    match block.terminator().kind() {
        GenericLIRTerminatorKind::Return(value) => *value,
        GenericLIRTerminatorKind::Branch(_)
        | GenericLIRTerminatorKind::ConditionalBranch { .. }
        | GenericLIRTerminatorKind::SwitchEnum { .. }
        | GenericLIRTerminatorKind::Unreachable { .. }
        | GenericLIRTerminatorKind::Trap => {
            panic!("the straight-line source fixture should end by returning")
        }
    }
}

fn lower(text: &str) -> GenericLIRProgram {
    let checked = checked_program(text);
    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free basic fixture should lower to generic LIR")
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect("source should pass semantic analysis")
}

fn checked_program_with_scraps(text: &str) -> CheckedProgram {
    let parsed = parse_source_with_scraps(text);
    check_module_with_scraps(
        KernelSyntaxInput::new(parsed.kernel.module()),
        0,
        &parsed.module,
        &parsed.declaration_scraps,
        &parsed.statement_scraps,
    )
    .expect("source should pass semantic analysis")
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse("basic-lowering-contract.lace", text)
}

struct ParsedSourceWithScraps {
    kernel: ParsedPlainModule,
    module: ModuleSyntax,
    declaration_scraps: Vec<ParsedDeclarationScrapReference>,
    statement_scraps: Vec<ParsedStatementScrapReference>,
}

fn parse_source_with_scraps(text: &str) -> ParsedSourceWithScraps {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let source_id = sources.add_source("basic-lowering-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .expect("the fixture should contain a module chunk");
    let graph =
        lace_literate::resolve_scraps_in_document([DocumentCodeBlock::new(&lexed, &chunks)])
            .expect("the fixture scraps should resolve");
    let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("the module chunk should parse");
    let mut declaration_scraps = Vec::new();
    let mut statement_scraps = Vec::new();
    let lexed_code_blocks = vec![lexed];

    for declaration in module.declarations() {
        match declaration {
            DeclarationSyntax::Alias(_) | DeclarationSyntax::Enum(_) => {}
            DeclarationSyntax::Function(function) => {
                for statement in function.body().statements() {
                    let StatementSyntax::ScrapReference(reference) = statement else {
                        continue;
                    };
                    statement_scraps.push(
                        lace_syntax::parse_resolved_statement_scrap_reference(
                            &lexed_code_blocks,
                            &graph,
                            0,
                            reference,
                        )
                        .expect("the statement scrap reference should parse"),
                    );
                }
            }
            DeclarationSyntax::Import(_)
            | DeclarationSyntax::Foreign(_)
            | DeclarationSyntax::Interface(_)
            | DeclarationSyntax::Implementation(_)
            | DeclarationSyntax::Kernel(_)
            | DeclarationSyntax::CoreType(_)
            | DeclarationSyntax::CoreFunction(_)
            | DeclarationSyntax::TargetFacility(_)
            | DeclarationSyntax::Operator(_)
            | DeclarationSyntax::PrecedenceGroup(_)
            | DeclarationSyntax::Struct(_) => {}
            DeclarationSyntax::ScrapReference(reference) => declaration_scraps.push(
                lace_syntax::parse_resolved_declaration_scrap_reference(
                    &lexed_code_blocks,
                    &graph,
                    0,
                    reference,
                )
                .expect("the declaration scrap reference should parse"),
            ),
        }
    }

    ParsedSourceWithScraps {
        kernel,
        module,
        declaration_scraps,
        statement_scraps,
    }
}
