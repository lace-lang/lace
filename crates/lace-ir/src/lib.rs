#![allow(
    clippy::upper_case_acronyms,
    reason = "LIR, HIR, and ID are repository-wide spellings for compiler acronyms."
)]

//! Lowered intermediate representation for the early Lace compiler.
//!
//! This crate owns the boundary between checked HIR and the representation used
//! by backends. HIR is still close to the user's program: it preserves source
//! declarations, statement scraps, and semantic type handles. LIR is closer to
//! executable control flow: functions contain named basic blocks, non-terminator
//! instructions define explicit value IDs, and every block ends with a
//! terminator.
//!
//! The current LIR is intentionally small. It is the first backend-facing shape
//! that can express the initial `return 0` language slice, while leaving obvious
//! room for later branches, calls, locals, and richer primitive types.
//!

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

// # Lowered Intermediate Representation
//
// LIR is the first compiler representation that asks downstream phases to think
// in terms of executable structure rather than source-language syntax. The
// semantic checker has already decided what the program means well enough for
// this slice: names and primitive types have been checked, invalid expressions
// have been kept out of successful HIR, and statement scraps have been resolved
// into parsed HIR bodies. Lowering is therefore free to be strict about HIR
// invariants while still issuing ordinary diagnostics for backend limitations
// that are not user-language errors.
//
// The file is organized in the same order as the phase itself:
//
// - public entry points for lowering and debug dumps,
// - the LIR data model that backend crates consume,
// - the private HIR-to-LIR lowering algorithm,
// - the debug tree dumper used by tests and early inspection, and
// - tests that exercise the public API rather than private helper details.

// ## Public Phase Boundary
//
// Callers hand this crate checked HIR and either receive a complete LIR module
// list or a collection of lowering diagnostics. The API deliberately accepts a
// slice of modules because one literate source document can produce multiple
// parsed module chunks before compilation joins them for a single emit request.

/// Lowers checked HIR modules into backend-facing LIR modules.
///
/// Successful semantic analysis is a precondition for this function. In
/// particular, HIR error expressions and `TypeID::ERROR` values are compiler
/// invariant violations at this point, not recoverable Lace-language errors.
/// Unsupported-but-well-formed HIR is reported through `LoweringError`.
///
pub fn lower_hir_modules(modules: &[HIRModule]) -> Result<Vec<LIRModule>, LoweringError> {
    let mut lowerer = HIRToLIRLowerer::new();

    // Lowering accumulates diagnostics across the whole request so clients can
    // show every backend-facing limitation they hit, while each malformed module
    // or function is omitted from the partial result that will be discarded on
    // error.
    //
    let modules = modules
        .iter()
        .filter_map(|module| lowerer.lower_module(module))
        .collect();

    lowerer.finish(modules)
}

/// Lowers one checked HIR module into one LIR module.
///
/// This is a convenience wrapper for tests and clients that already know they
/// are working with a single parsed module chunk.
///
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
///
pub fn dump_lir_module(module: &LIRModule) -> String {
    dump_lir_modules(std::slice::from_ref(module))
}

/// Formats LIR modules as a simple debug tree.
///
/// The textual form follows LIR structure rather than source syntax. It is a
/// cheap observation point for behavior tests; it is not part of the Lace
/// language surface.
///
pub fn dump_lir_modules(modules: &[LIRModule]) -> String {
    let mut dumper = LIRTreeDumper::new();

    for module in modules {
        dumper.dump_module(module);
    }

    dumper.finish()
}

// ## Representation
//
// The representation starts with modules and functions because those are still
// natural compilation units for the backend. Inside a function, however, LIR
// switches to control-flow terminology: blocks contain instructions and an
// explicit terminator. This first slice always emits a single `entry` block, but
// the public shape already teaches the backend to expect a block list.

/// LIR for one checked module chunk after lowering from HIR.
///
/// A module preserves the source span and function ordering of its HIR input.
/// It does not own name-resolution context; all semantic information needed by
/// later phases should be represented directly in the lowered functions.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRModule {
    span: Span,
    functions: Vec<LIRFunction>,
}

impl LIRModule {
    /// Returns the source span covered by this module.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns lowered functions in source order.
    ///
    pub fn functions(&self) -> &[LIRFunction] {
        &self.functions
    }
}

/// LIR for a function with explicit basic blocks.
///
/// Functions keep their source-level name and lowered signature, then present
/// their executable body as a sequence of basic blocks. Later control-flow
/// features can add more blocks without changing the backend's basic traversal
/// model.
///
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
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the function name.
    ///
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns lowered positional parameters in declaration order.
    ///
    pub fn parameters(&self) -> &[LIRParameter] {
        &self.parameters
    }

    /// Returns the lowered function result type.
    ///
    pub fn return_type(&self) -> LIRType {
        self.return_type
    }

    /// Returns basic blocks in layout order.
    ///
    /// The first lowering slice emits exactly one `entry` block.
    ///
    pub fn blocks(&self) -> &[LIRBlock] {
        &self.blocks
    }
}

/// LIR for a lowered positional function parameter.
///
/// Parameters are part of the backend-facing function signature. The early
/// language slice has positional, unlabeled parameters, so LIR keeps only the
/// internal name and concrete lowered type.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRParameter {
    span: Span,
    name: String,
    parameter_type: LIRType,
}

impl LIRParameter {
    /// Returns the source span covered by this parameter.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the parameter name.
    ///
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the lowered parameter type.
    ///
    pub fn parameter_type(&self) -> LIRType {
        self.parameter_type
    }
}

/// Concrete type known to LIR and backend code generation.
///
/// HIR refers to semantic type handles. LIR uses a closed, backend-facing type
/// enum so later phases can pattern-match on representation choices directly.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LIRType {
    /// Signed 32-bit integer.
    ///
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
///
/// Value IDs are local to a function body. They identify instruction results
/// and can be used by terminators or later instructions without carrying Rust
/// references through the IR.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LIRValueID(usize);

impl LIRValueID {
    /// Returns the zero-based value index inside its function.
    ///
    pub fn index(self) -> usize {
        self.0
    }
}

/// LIR for a basic block with an explicit terminator.
///
/// A block's instruction list deliberately excludes its terminator. This mirrors
/// the standard compiler invariant that control-flow transfer is the final
/// operation in a block.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRBlock {
    span: Span,
    name: String,
    instructions: Vec<LIRInstruction>,
    terminator: LIRTerminator,
}

impl LIRBlock {
    /// Returns the source span covered by the HIR block that produced this LIR block.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the block label.
    ///
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns non-terminator instructions in order.
    ///
    pub fn instructions(&self) -> &[LIRInstruction] {
        &self.instructions
    }

    /// Returns the explicit block terminator.
    ///
    pub fn terminator(&self) -> &LIRTerminator {
        &self.terminator
    }
}

/// Non-terminator LIR instructions.
///
/// Each instruction currently defines exactly one value. That is enough for the
/// first expression-lowering slice and keeps value numbering obvious in the
/// debug dump.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LIRInstruction {
    /// Defines an integer constant value.
    ///
    IntegerConstant(LIRIntegerConstantInstruction),
}

impl LIRInstruction {
    /// Returns the value defined by this instruction.
    ///
    pub fn result(&self) -> LIRValueID {
        match self {
            LIRInstruction::IntegerConstant(instruction) => instruction.result(),
        }
    }
}

/// LIR instruction that defines an integer constant.
///
/// The instruction preserves the literal spelling so later diagnostics, dumps,
/// or constant-folding work can distinguish source forms if needed. Its value
/// type records the semantic integer type after lowering.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRIntegerConstantInstruction {
    span: Span,
    result: LIRValueID,
    text: String,
    value_type: LIRType,
}

impl LIRIntegerConstantInstruction {
    /// Returns the source span covered by the integer literal.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the value defined by this constant instruction.
    ///
    pub fn result(&self) -> LIRValueID {
        self.result
    }

    /// Returns the original integer literal spelling.
    ///
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Returns the lowered type of the produced integer value.
    ///
    pub fn value_type(&self) -> LIRType {
        self.value_type
    }
}

/// Terminator instructions that end LIR basic blocks.
///
/// Terminators are separate from ordinary instructions because they define the
/// outgoing control-flow edge of a block. The first slice has only returns; later
/// conditional and looping constructs will extend this enum.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LIRTerminator {
    /// Returns from the current function.
    ///
    Return(LIRReturnTerminator),
}

impl LIRTerminator {
    /// Returns the source span that produced this terminator.
    ///
    pub fn span(&self) -> Span {
        match self {
            LIRTerminator::Return(terminator) => terminator.span(),
        }
    }
}

/// LIR return terminator.
///
/// Value-returning functions carry the returned value ID. The optional shape is
/// reserved for the future `Unit` model, where a function can return without a
/// value.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LIRReturnTerminator {
    span: Span,
    value: Option<LIRValueID>,
}

impl LIRReturnTerminator {
    /// Returns the source span covered by the HIR return statement.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the returned value, if this is a value-returning function.
    ///
    pub fn value(&self) -> Option<LIRValueID> {
        self.value
    }
}

/// Error returned when lowering cannot produce complete LIR.
///
/// Diagnostics here describe backend-facing lowering failures, such as an HIR
/// type that exists semantically but has not yet been assigned an LIR encoding.
/// Violations of semantic-analysis invariants panic instead of being wrapped in
/// this error.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoweringError {
    diagnostics: Vec<Diagnostic>,
}

impl LoweringError {
    /// Returns structured diagnostics emitted by lowering.
    ///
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

// ## Lowering HIR Into LIR
//
// The lowering algorithm is intentionally direct. It walks modules and
// functions in source order, translates semantic type handles to concrete LIR
// types, and builds the one entry block that the current language slice can
// express. The important design boundary is not algorithmic cleverness; it is
// keeping malformed HIR out of backend code while still reporting ordinary
// unsupported-lowering cases as diagnostics.
//

struct HIRToLIRLowerer {
    diagnostics: Vec<Diagnostic>,
}

impl HIRToLIRLowerer {
    fn new() -> Self {
        Self {
            diagnostics: Vec::new(),
        }
    }

    fn lower_module(&mut self, module: &HIRModule) -> Option<LIRModule> {
        let diagnostics_before = self.diagnostics.len();

        // Modules are independent lowering units for diagnostics, but this
        // phase keeps all diagnostics in one sink so a compile request can
        // report every currently unsupported construct it found.
        //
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
        let return_type = self.lower_semantic_type(function.return_type(), function.name_span())?;
        let mut entry_block = EntryBlockBuilder::new(function.body().span());

        // The current HIR statement subset has no branches or local bindings, so
        // every function body lowers into a single entry block. Scrap references
        // are flattened here because they are presentational structure rather
        // than runtime control flow.
        //
        entry_block.extend_from_hir_block(function.body(), self);

        let block = entry_block.finish(self)?;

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
        let parameter_type =
            self.lower_semantic_type(parameter.type_id(), parameter.name_span())?;

        Some(LIRParameter {
            span: parameter.span(),
            name: parameter.name().to_owned(),
            parameter_type,
        })
    }

    fn lower_semantic_type(&mut self, type_id: TypeID, label_span: Span) -> Option<LIRType> {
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

struct EntryBlockBuilder {
    block_span: Span,
    instructions: Vec<LIRInstruction>,
    terminator: Option<LIRTerminator>,
    next_value_index: usize,
}

impl EntryBlockBuilder {
    fn new(block_span: Span) -> Self {
        Self {
            block_span,
            instructions: Vec::new(),
            terminator: None,
            next_value_index: 0,
        }
    }

    fn extend_from_hir_block(&mut self, block: &HIRBlock, lowerer: &mut HIRToLIRLowerer) {
        for statement in block.statements() {
            self.extend_from_hir_statement(statement, lowerer);
        }
    }

    fn extend_from_hir_statement(
        &mut self,
        statement: &HIRStatement,
        lowerer: &mut HIRToLIRLowerer,
    ) {
        match statement {
            HIRStatement::Return(statement) => self.lower_return_statement(statement, lowerer),
            HIRStatement::ScrapReference(statement) => {
                self.lower_statement_scrap_reference(statement, lowerer);
            }
        }
    }

    fn lower_return_statement(
        &mut self,
        statement: &HIRReturnStatement,
        lowerer: &mut HIRToLIRLowerer,
    ) {
        if !self.require_open_terminator(statement.span(), lowerer) {
            return;
        }

        // A return statement becomes the entry block terminator only if its
        // returned expression lowered cleanly. If expression lowering reports a
        // diagnostic, the enclosing function is discarded along with the partial
        // block.
        //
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
        lowerer: &mut HIRToLIRLowerer,
    ) {
        if !self.require_open_terminator(statement.span(), lowerer) {
            return;
        }

        // Scraps are already resolved and semantically checked. LIR removes the
        // presentational boundary and appends each definition body in resolved
        // order, exactly as if those statements had appeared at the reference
        // site in source order.
        //
        for body in statement.definition_bodies() {
            self.extend_from_hir_block(body, lowerer);
        }
    }

    fn lower_expression(
        &mut self,
        expression: &HIRExpression,
        lowerer: &mut HIRToLIRLowerer,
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
        lowerer: &mut HIRToLIRLowerer,
    ) -> Option<LIRValueID> {
        let value_type = lowerer.lower_semantic_type(expression.type_id(), expression.span())?;
        let result = self.next_value();

        self.instructions.push(LIRInstruction::IntegerConstant(
            LIRIntegerConstantInstruction {
                span: expression.span(),
                result,
                text: expression.text().to_owned(),
                value_type,
            },
        ));

        Some(result)
    }

    fn next_value(&mut self) -> LIRValueID {
        let value = LIRValueID(self.next_value_index);

        self.next_value_index += 1;

        value
    }

    fn require_open_terminator(&mut self, span: Span, lowerer: &mut HIRToLIRLowerer) -> bool {
        if self.terminator.is_none() {
            return true;
        }

        // A later CFG-building lowerer will split control-flow paths before
        // reaching this check. In the one-entry-block slice, any statement after
        // a terminator is structurally unreachable.
        //
        lowerer.diagnostics.push(Diagnostic::new(
            Severity::Error,
            "statement is unreachable after an LIR terminator",
            Label::new(span, "unreachable statement"),
        ));

        false
    }

    fn finish(self, lowerer: &mut HIRToLIRLowerer) -> Option<LIRBlock> {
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

// ## Debug Tree Dumps
//
// The dumper is deliberately boring: it walks the public LIR accessors and
// prints a compact tree. That keeps tests aimed at observable LIR structure
// without making the dump itself a stability promise.
//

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
                        format_diagnostic_display(&parameter.parameter_type())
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
                format_diagnostic_display(&instruction.value_type())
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

// ## Tests
//
// These tests exercise the public lowering API from parsed and semantically
// checked Lace snippets. They intentionally use the debug dump only as a cheap
// observation point for real behavior: parameters survive lowering, statement
// scraps flatten into the entry block, and malformed control flow reports the
// diagnostics promised by the lowering boundary.
//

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
        assert_eq!(instruction.value_type(), LIRType::Int32);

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
        assert_eq!(parameter.parameter_type(), LIRType::Int32);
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
