#![allow(
    clippy::upper_case_acronyms,
    reason = "LIR, HIR, and ID are repository-wide spellings for compiler acronyms."
)]

use std::error::Error;
use std::fmt::{self, Write};

use lace_diagnostics::{
    format_diagnostic_display, Diagnostic, DiagnosticDisplay, DiagnosticFormatter, Label, Severity,
};
use lace_sema::{
    HIRBlock, HIRExpression, HIRFunction, HIRIntegerLiteralExpression, HIRModule, HIRParameter,
    HIRReturnStatement, HIRStatement, HIRStatementScrapReference, TypeID,
};
use lace_source::Span;

/// Lowers checked HIR modules into LIR modules.
pub fn lower_hir_modules(modules: &[HIRModule]) -> Result<Vec<LIRModule>, LoweringError> {
    let mut lowerer = Lowerer::new();
    let modules = modules
        .iter()
        .filter_map(|module| lowerer.lower_module(module))
        .collect();

    lowerer.finish(modules)
}

/// Lowers one checked HIR module into LIR.
pub fn lower_hir_module(module: &HIRModule) -> Result<LIRModule, LoweringError> {
    let mut modules = lower_hir_modules(std::slice::from_ref(module))?;

    Ok(modules
        .pop()
        .expect("lowering one HIR module should produce one LIR module"))
}

/// Formats one LIR module as a simple debug tree.
///
/// The dump is intended for tests and early compiler debugging, not as a stable
/// interchange format.
pub fn dump_lir_module(module: &LIRModule) -> String {
    dump_lir_modules(std::slice::from_ref(module))
}

/// Formats LIR modules as a simple debug tree.
pub fn dump_lir_modules(modules: &[LIRModule]) -> String {
    let mut dumper = LIRTreeDumper::new();

    for module in modules {
        dumper.dump_module(module);
    }

    dumper.finish()
}

/// LIR for one module after lowering from HIR.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRModule {
    span: Span,
    functions: Vec<LIRFunction>,
}

impl LIRModule {
    /// Returns the source span covered by this module.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns lowered functions in source order.
    pub fn functions(&self) -> &[LIRFunction] {
        &self.functions
    }
}

/// LIR for a function with explicit basic blocks.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRFunction {
    span: Span,
    name: String,
    parameters: Vec<LIRParameter>,
    return_type: LIRType,
    blocks: Vec<LIRBlock>,
}

impl LIRFunction {
    /// Returns the source span covered by this function.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the function name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns lowered positional parameters in declaration order.
    pub fn parameters(&self) -> &[LIRParameter] {
        &self.parameters
    }

    /// Returns the lowered function result type.
    pub fn return_type(&self) -> LIRType {
        self.return_type
    }

    /// Returns basic blocks in layout order.
    ///
    /// The first lowering slice emits exactly one `entry` block.
    pub fn blocks(&self) -> &[LIRBlock] {
        &self.blocks
    }
}

/// LIR for a lowered positional function parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRParameter {
    span: Span,
    name: String,
    type_id: LIRType,
}

impl LIRParameter {
    /// Returns the source span covered by this parameter.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the parameter name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the lowered parameter type.
    pub fn type_id(&self) -> LIRType {
        self.type_id
    }
}

/// Primitive or lowered type known to LIR.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LIRType {
    /// Signed 32-bit integer.
    Int32,
}

impl DiagnosticDisplay for LIRType {
    fn fmt_diagnostic(&self, formatter: &mut DiagnosticFormatter<'_>) -> fmt::Result {
        match self {
            LIRType::Int32 => formatter.write_str("Int32"),
        }
    }
}

/// Stable handle for an SSA-like LIR value inside one function.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LIRValueID(usize);

impl LIRValueID {
    /// Returns the zero-based value index inside its function.
    pub fn index(self) -> usize {
        self.0
    }
}

/// LIR for a basic block with an explicit terminator.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRBlock {
    span: Span,
    name: String,
    instructions: Vec<LIRInstruction>,
    terminator: LIRTerminator,
}

impl LIRBlock {
    /// Returns the source span covered by the HIR block that produced this LIR block.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the block label.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns non-terminator instructions in order.
    pub fn instructions(&self) -> &[LIRInstruction] {
        &self.instructions
    }

    /// Returns the explicit block terminator.
    pub fn terminator(&self) -> &LIRTerminator {
        &self.terminator
    }
}

/// Non-terminator LIR instructions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LIRInstruction {
    /// Defines an integer constant value.
    IntegerConstant(LIRIntegerConstantInstruction),
}

impl LIRInstruction {
    /// Returns the value defined by this instruction.
    pub fn result(&self) -> LIRValueID {
        match self {
            LIRInstruction::IntegerConstant(instruction) => instruction.result(),
        }
    }
}

/// LIR instruction that defines an integer constant.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRIntegerConstantInstruction {
    span: Span,
    result: LIRValueID,
    text: String,
    type_id: LIRType,
}

impl LIRIntegerConstantInstruction {
    /// Returns the source span covered by the integer literal.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the value defined by this constant instruction.
    pub fn result(&self) -> LIRValueID {
        self.result
    }

    /// Returns the original integer literal spelling.
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Returns the lowered integer type.
    pub fn type_id(&self) -> LIRType {
        self.type_id
    }
}

/// Terminator instructions that end LIR basic blocks.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LIRTerminator {
    /// Returns from the current function.
    Return(LIRReturnTerminator),
}

impl LIRTerminator {
    /// Returns the source span that produced this terminator.
    pub fn span(&self) -> Span {
        match self {
            LIRTerminator::Return(terminator) => terminator.span(),
        }
    }
}

/// LIR return terminator.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRReturnTerminator {
    span: Span,
    value: Option<LIRValueID>,
}

impl LIRReturnTerminator {
    /// Returns the source span covered by the HIR return statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the returned value, if this is a value-returning function.
    pub fn value(&self) -> Option<LIRValueID> {
        self.value
    }
}

/// Error returned when lowering rejects checked HIR.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoweringError {
    diagnostics: Vec<Diagnostic>,
}

impl LoweringError {
    /// Returns structured diagnostics emitted by lowering.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }
}

impl fmt::Display for LoweringError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.diagnostics.as_slice() {
            [] => formatter.write_str("lowering failed"),
            [diagnostic] => write!(formatter, "lowering failed: {}", diagnostic.message()),
            diagnostics => write!(
                formatter,
                "lowering failed with {} diagnostics",
                diagnostics.len()
            ),
        }
    }
}

impl Error for LoweringError {}

struct Lowerer {
    diagnostics: Vec<Diagnostic>,
}

impl Lowerer {
    fn new() -> Self {
        Self {
            diagnostics: Vec::new(),
        }
    }

    fn lower_module(&mut self, module: &HIRModule) -> Option<LIRModule> {
        let diagnostics_before = self.diagnostics.len();
        let functions = module
            .functions()
            .iter()
            .filter_map(|function| self.lower_function(function))
            .collect();

        if self.diagnostics.len() == diagnostics_before {
            Some(LIRModule {
                span: module.span(),
                functions,
            })
        } else {
            None
        }
    }

    fn lower_function(&mut self, function: &HIRFunction) -> Option<LIRFunction> {
        let diagnostics_before = self.diagnostics.len();
        let parameters = self.lower_parameters(function.parameters());
        let return_type = self.lower_type(function.return_type(), function.name_span())?;
        let mut block_lowerer = BlockLowerer::new(function.body().span());

        block_lowerer.lower_block(function.body(), self);

        let block = block_lowerer.finish(self)?;

        if self.diagnostics.len() == diagnostics_before {
            Some(LIRFunction {
                span: function.span(),
                name: function.name().to_owned(),
                parameters,
                return_type,
                blocks: vec![block],
            })
        } else {
            None
        }
    }

    fn lower_parameters(&mut self, parameters: &[HIRParameter]) -> Vec<LIRParameter> {
        parameters
            .iter()
            .filter_map(|parameter| self.lower_parameter(parameter))
            .collect()
    }

    fn lower_parameter(&mut self, parameter: &HIRParameter) -> Option<LIRParameter> {
        let type_id = self.lower_type(parameter.type_id(), parameter.name_span())?;

        Some(LIRParameter {
            span: parameter.span(),
            name: parameter.name().to_owned(),
            type_id,
        })
    }

    fn lower_type(&mut self, type_id: TypeID, label_span: Span) -> Option<LIRType> {
        assert_ne!(
            type_id,
            TypeID::ERROR,
            "HIR error types must not reach LIR lowering"
        );

        if type_id == TypeID::INT32 {
            return Some(LIRType::Int32);
        }

        self.diagnostics.push(Diagnostic::new(
            Severity::Error,
            format!(
                "unsupported HIR type `{}`",
                format_diagnostic_display(&type_id)
            ),
            Label::new(label_span, "type cannot be lowered yet"),
        ));

        None
    }

    fn finish<T>(self, value: T) -> Result<T, LoweringError> {
        if self.diagnostics.is_empty() {
            Ok(value)
        } else {
            Err(LoweringError {
                diagnostics: self.diagnostics,
            })
        }
    }
}

struct BlockLowerer {
    block_span: Span,
    instructions: Vec<LIRInstruction>,
    terminator: Option<LIRTerminator>,
    next_value_index: usize,
}

impl BlockLowerer {
    fn new(block_span: Span) -> Self {
        Self {
            block_span,
            instructions: Vec::new(),
            terminator: None,
            next_value_index: 0,
        }
    }

    fn lower_block(&mut self, block: &HIRBlock, lowerer: &mut Lowerer) {
        for statement in block.statements() {
            self.lower_statement(statement, lowerer);
        }
    }

    fn lower_statement(&mut self, statement: &HIRStatement, lowerer: &mut Lowerer) {
        match statement {
            HIRStatement::Return(statement) => self.lower_return_statement(statement, lowerer),
            HIRStatement::ScrapReference(statement) => {
                self.lower_statement_scrap_reference(statement, lowerer);
            }
        }
    }

    fn lower_return_statement(&mut self, statement: &HIRReturnStatement, lowerer: &mut Lowerer) {
        if !self.require_open_terminator(statement.span(), lowerer) {
            return;
        }

        let diagnostics_before = lowerer.diagnostics.len();
        let value = self.lower_expression(statement.expression(), lowerer);

        if lowerer.diagnostics.len() == diagnostics_before {
            self.terminator = Some(LIRTerminator::Return(LIRReturnTerminator {
                span: statement.span(),
                value,
            }));
        }
    }

    fn lower_statement_scrap_reference(
        &mut self,
        statement: &HIRStatementScrapReference,
        lowerer: &mut Lowerer,
    ) {
        if !self.require_open_terminator(statement.span(), lowerer) {
            return;
        }

        for body in statement.definition_bodies() {
            self.lower_block(body, lowerer);
        }
    }

    fn lower_expression(
        &mut self,
        expression: &HIRExpression,
        lowerer: &mut Lowerer,
    ) -> Option<LIRValueID> {
        match expression {
            HIRExpression::Error(_) => {
                panic!("HIR error expressions must not reach LIR lowering")
            }
            HIRExpression::IntegerLiteral(expression) => {
                self.lower_integer_literal_expression(expression, lowerer)
            }
        }
    }

    fn lower_integer_literal_expression(
        &mut self,
        expression: &HIRIntegerLiteralExpression,
        lowerer: &mut Lowerer,
    ) -> Option<LIRValueID> {
        let type_id = lowerer.lower_type(expression.type_id(), expression.span())?;
        let result = self.next_value();

        self.instructions.push(LIRInstruction::IntegerConstant(
            LIRIntegerConstantInstruction {
                span: expression.span(),
                result,
                text: expression.text().to_owned(),
                type_id,
            },
        ));

        Some(result)
    }

    fn next_value(&mut self) -> LIRValueID {
        let value = LIRValueID(self.next_value_index);

        self.next_value_index += 1;

        value
    }

    fn require_open_terminator(&mut self, span: Span, lowerer: &mut Lowerer) -> bool {
        if self.terminator.is_none() {
            return true;
        }

        lowerer.diagnostics.push(Diagnostic::new(
            Severity::Error,
            "statement is unreachable after an LIR terminator",
            Label::new(span, "unreachable statement"),
        ));

        false
    }

    fn finish(self, lowerer: &mut Lowerer) -> Option<LIRBlock> {
        let Some(terminator) = self.terminator else {
            lowerer.diagnostics.push(Diagnostic::new(
                Severity::Error,
                "function body did not produce an LIR terminator",
                Label::new(self.block_span, "expected a return terminator"),
            ));

            return None;
        };

        Some(LIRBlock {
            span: self.block_span,
            name: "entry".to_owned(),
            instructions: self.instructions,
            terminator,
        })
    }
}

struct LIRTreeDumper {
    output: String,
    indent: usize,
}

impl LIRTreeDumper {
    fn new() -> Self {
        Self {
            output: String::new(),
            indent: 0,
        }
    }

    fn finish(self) -> String {
        self.output
    }

    fn dump_module(&mut self, module: &LIRModule) {
        self.line("module");
        self.indented(|dumper| {
            for function in module.functions() {
                dumper.dump_function(function);
            }
        });
    }

    fn dump_function(&mut self, function: &LIRFunction) {
        if function.parameters().is_empty() {
            self.line(format_args!(
                "function {} -> {}",
                function.name(),
                format_diagnostic_display(&function.return_type())
            ));
        } else {
            let parameters = function
                .parameters()
                .iter()
                .map(|parameter| {
                    format!(
                        "{}: {}",
                        parameter.name(),
                        format_diagnostic_display(&parameter.type_id())
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");

            self.line(format_args!(
                "function {}({parameters}) -> {}",
                function.name(),
                format_diagnostic_display(&function.return_type())
            ));
        }
        self.indented(|dumper| {
            for block in function.blocks() {
                dumper.dump_block(block);
            }
        });
    }

    fn dump_block(&mut self, block: &LIRBlock) {
        self.line(format_args!("block {}", block.name()));
        self.indented(|dumper| {
            for instruction in block.instructions() {
                dumper.dump_instruction(instruction);
            }

            dumper.dump_terminator(block.terminator());
        });
    }

    fn dump_instruction(&mut self, instruction: &LIRInstruction) {
        match instruction {
            LIRInstruction::IntegerConstant(instruction) => self.line(format_args!(
                "{} = integer {} : {}",
                value_name(instruction.result()),
                instruction.text(),
                format_diagnostic_display(&instruction.type_id())
            )),
        }
    }

    fn dump_terminator(&mut self, terminator: &LIRTerminator) {
        match terminator {
            LIRTerminator::Return(terminator) => match terminator.value() {
                Some(value) => self.line(format_args!("return {}", value_name(value))),
                None => self.line("return"),
            },
        }
    }

    fn indented(&mut self, write_nested: impl FnOnce(&mut Self)) {
        self.indent += 1;
        write_nested(self);
        self.indent -= 1;
    }

    fn line(&mut self, line: impl fmt::Display) {
        for _ in 0..self.indent {
            self.output.push_str("  ");
        }

        writeln!(&mut self.output, "{line}").expect("writing to a string should not fail");
    }
}

fn value_name(value: LIRValueID) -> String {
    format!("%{}", value.index())
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_literate::{DocumentCodeBlock, TokenRange};
    use lace_sema::{check_module, check_module_with_scraps};
    use lace_source::{BytePosition, SourceManager};
    use lace_syntax::{
        DeclarationSyntax, ModuleSyntax, ParsedDeclarationScrapReference,
        ParsedStatementScrapReference, StatementSyntax,
    };

    #[test]
    fn lowers_return_zero_to_entry_block_with_return_terminator() {
        let hir_module = checked_module("func main() -> Int32\n{\n    return 0\n}\n");

        let lir_module = lower_hir_module(&hir_module).expect("HIR should lower to LIR");

        assert_eq!(lir_module.functions().len(), 1);

        let function = &lir_module.functions()[0];

        assert_eq!(function.name(), "main");
        assert!(function.parameters().is_empty());
        assert_eq!(function.return_type(), LIRType::Int32);
        assert_eq!(function.blocks().len(), 1);

        let block = &function.blocks()[0];

        assert_eq!(block.name(), "entry");
        assert_eq!(block.instructions().len(), 1);

        let LIRInstruction::IntegerConstant(instruction) = &block.instructions()[0];

        assert_eq!(instruction.result(), LIRValueID(0));
        assert_eq!(instruction.text(), "0");
        assert_eq!(instruction.type_id(), LIRType::Int32);

        let LIRTerminator::Return(terminator) = block.terminator();

        assert_eq!(terminator.value(), Some(LIRValueID(0)));
        assert_eq!(
            dump_lir_module(&lir_module),
            "module\n  function main -> Int32\n    block entry\n      %0 = integer 0 : Int32\n      return %0\n"
        );
    }

    #[test]
    fn lowers_function_parameters() {
        let hir_module = checked_module(
            "func ignored(value: Int32) -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        );

        let lir_module = lower_hir_module(&hir_module).expect("HIR should lower to LIR");
        let function = &lir_module.functions()[0];

        assert_eq!(function.parameters().len(), 1);

        let parameter = &function.parameters()[0];

        assert_eq!(parameter.name(), "value");
        assert_eq!(parameter.type_id(), LIRType::Int32);
        assert_eq!(
            dump_lir_module(&lir_module),
            "module\n  function ignored(value: Int32) -> Int32\n    block entry\n      %0 = integer 0 : Int32\n      return %0\n"
        );
    }

    #[test]
    fn lowers_statement_scrap_definition_bodies_into_the_entry_block() {
        let hir_module = checked_module_with_scraps(
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n\
             <<program body>>=\n\
                 return 0\n",
        );

        let lir_module = lower_hir_module(&hir_module).expect("scrap HIR should lower to LIR");

        assert_eq!(
            dump_lir_module(&lir_module),
            "module\n  function main -> Int32\n    block entry\n      %0 = integer 0 : Int32\n      return %0\n"
        );
    }

    #[test]
    fn rejects_function_body_without_return_terminator() {
        let hir_module = checked_module("func main() -> Int32\n{\n}\n");

        let error = lower_hir_module(&hir_module).expect_err("missing terminator should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "function body did not produce an LIR terminator"
        );
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "expected a return terminator"
        );
    }

    #[test]
    fn rejects_statements_after_a_return_terminator() {
        let hir_module = checked_module("func main() -> Int32\n{\n    return 0\n    return 1\n}\n");

        let error = lower_hir_module(&hir_module).expect_err("unreachable return should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "statement is unreachable after an LIR terminator"
        );
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "unreachable statement"
        );
    }

    fn checked_module(text: &str) -> HIRModule {
        let module = parse_module(text);

        check_module(&module).expect("source should pass semantic analysis")
    }

    fn checked_module_with_scraps(text: &str) -> HIRModule {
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
        let source_id = sources.add_source("test.lace", text);
        let source = sources.source(source_id).unwrap();
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .unwrap();
        let lexed_code_block = lace_lex::lex_code_block(source, whole_file_span).unwrap();
        let chunks = lace_literate::chunk_code_block(&lexed_code_block);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));

        lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk).unwrap()
    }

    struct ParsedSourceWithScraps {
        module: ModuleSyntax,
        declaration_scraps: Vec<ParsedDeclarationScrapReference>,
        statement_scraps: Vec<ParsedStatementScrapReference>,
    }

    fn parse_source_with_scraps(text: &str) -> ParsedSourceWithScraps {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("test.lace", text);
        let source = sources.source(source_id).unwrap();
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .unwrap();
        let lexed_code_block = lace_lex::lex_code_block(source, whole_file_span).unwrap();
        let chunks = lace_literate::chunk_code_block(&lexed_code_block);
        let module_chunk = chunks.module_chunk().unwrap();
        let graph = lace_literate::resolve_scraps_in_document([DocumentCodeBlock::new(
            &lexed_code_block,
            &chunks,
        )])
        .unwrap();
        let module = lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk).unwrap();
        let mut declaration_scraps = Vec::new();
        let mut statement_scraps = Vec::new();
        let lexed_code_blocks = vec![lexed_code_block];

        for declaration in module.declarations() {
            match declaration {
                DeclarationSyntax::Function(function) => {
                    for statement in function.body().statements() {
                        let StatementSyntax::ScrapReference(reference) = statement else {
                            continue;
                        };
                        let parsed_reference =
                            lace_syntax::parse_resolved_statement_scrap_reference(
                                &lexed_code_blocks,
                                &graph,
                                0,
                                reference,
                            )
                            .unwrap();

                        statement_scraps.push(parsed_reference);
                    }
                }
                DeclarationSyntax::ScrapReference(reference) => {
                    let parsed_reference = lace_syntax::parse_resolved_declaration_scrap_reference(
                        &lexed_code_blocks,
                        &graph,
                        0,
                        reference,
                    )
                    .unwrap();

                    declaration_scraps.push(parsed_reference);
                }
            }
        }

        ParsedSourceWithScraps {
            module,
            declaration_scraps,
            statement_scraps,
        }
    }
}
