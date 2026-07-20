//! Basic public contracts at the checked-HIR to generic-LIR boundary.
//!
//! These tests retain the non-generic behavioral core while observing only the
//! program-owned generic representation. Private constructors and phase-
//! invariant panics remain implementation details rather than integration API.

use lace_ir::{
    dump_lir_program, GenericLIRBuiltinType, GenericLIRCompileTimeTermKind,
    GenericLIRConcreteValue, GenericLIRDeclarationKind, GenericLIRFunction,
    GenericLIRInstructionKind, GenericLIRProgram, GenericLIRTerminatorKind, GenericLIRType,
};
use lace_literate::{DocumentCodeBlock, TokenRange};
use lace_sema::{check_module, check_module_with_scraps, CheckedProgram};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{
    DeclarationSyntax, ModuleSyntax, ParsedDeclarationScrapReference,
    ParsedStatementScrapReference, StatementSyntax,
};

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
    assert_eq!(block.name(), "entry");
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
        "module\n  function main -> Int32\n    block entry\n      %0 = integer 0 : Int32\n      return %0\n"
    );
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
        .expect("checked statement scraps should lower to generic LIR");
    let function = only_function(&program);
    let [block] = function.blocks() else {
        panic!("expanded statement scraps should produce one entry block")
    };

    assert_eq!(block.instructions().len(), 1);
    assert_eq!(returned_value(block), block.instructions()[0].result());
}

#[test]
fn a_function_body_without_a_return_reports_a_lowering_diagnostic() {
    let checked = checked_program("func main() -> Int32\n{\n}\n");

    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("a missing generic-LIR terminator should fail lowering");

    let [diagnostic] = error.diagnostics() else {
        panic!("a missing return should produce one focused diagnostic")
    };
    assert_eq!(
        diagnostic.message(),
        "function body did not produce an LIR terminator"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "expected a return terminator"
    );
}

#[test]
fn a_statement_after_return_reports_an_unreachable_diagnostic() {
    let checked = checked_program("func main() -> Int32\n{\n    return 0\n    return 1\n}\n");

    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("a statement after the block terminator should fail lowering");

    let [diagnostic] = error.diagnostics() else {
        panic!("an unreachable return should produce one focused diagnostic")
    };
    assert_eq!(
        diagnostic.message(),
        "statement is unreachable after an LIR terminator"
    );
    assert_eq!(diagnostic.primary().message(), "unreachable statement");
}

#[test]
fn unit_values_stop_at_the_explicit_generic_lir_capability_boundary() {
    let checked = checked_program("func make_unit() -> Unit\n{\n    return ()\n}\n");

    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("generic LIR should reject Unit values until it can represent them");

    let [diagnostic] = error.diagnostics() else {
        panic!("an unsupported Unit value should produce one focused diagnostic")
    };
    assert_eq!(
        diagnostic.message(),
        "generic LIR does not represent Unit values yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "Unit SSA values are not available in this lowering phase"
    );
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
    }
}

fn lower(text: &str) -> GenericLIRProgram {
    let checked = checked_program(text);
    lace_ir::lower_checked_program(&checked).expect("checked source should lower to generic LIR")
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(&module).expect("source should pass semantic analysis")
}

fn checked_program_with_scraps(text: &str) -> CheckedProgram {
    let parsed = parse_source_with_scraps(text);
    check_module_with_scraps(
        0,
        &parsed.module,
        &parsed.declaration_scraps,
        &parsed.statement_scraps,
    )
    .expect("source should pass semantic analysis")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("basic-lowering-contract.lace", text);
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

struct ParsedSourceWithScraps {
    module: ModuleSyntax,
    declaration_scraps: Vec<ParsedDeclarationScrapReference>,
    statement_scraps: Vec<ParsedStatementScrapReference>,
}

fn parse_source_with_scraps(text: &str) -> ParsedSourceWithScraps {
    let mut sources = SourceManager::new();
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
            DeclarationSyntax::Alias(_) => {}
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
            DeclarationSyntax::Interface(_) | DeclarationSyntax::Implementation(_) => {}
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
        module,
        declaration_scraps,
        statement_scraps,
    }
}
