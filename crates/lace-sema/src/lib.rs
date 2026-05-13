#![allow(
    clippy::upper_case_acronyms,
    reason = "HIR and ID are repository-wide spellings for compiler acronyms."
)]

use std::collections::HashMap;
use std::error::Error;
use std::fmt::{self, Write};

use lace_diagnostics::{
    format_diagnostic_display, Diagnostic, DiagnosticDisplay, DiagnosticFormatter, Label, Severity,
};
use lace_source::Span;
use lace_syntax::{
    BlockSyntax, DeclarationSyntax, ExpressionSyntax, FunctionDeclarationSyntax,
    IdentifierExpressionSyntax, ModuleSyntax, NamedTypeSyntax, ParameterSyntax,
    ParsedDeclarationScrapReference, ParsedStatementScrapReference, ReturnStatementSyntax,
    ScrapReferenceStatementSyntax, ScrapReferenceSyntax, StatementSequenceSyntax, StatementSyntax,
};

/// Converts a parsed module into HIR after the first semantic checks.
///
/// The first semantic slice supports direct function declarations with explicit
/// `-> Int32` return types and `return 0` style function bodies. Literate scrap
/// references should be resolved and parsed by a higher layer before this API is
/// asked to check their contents.
pub fn check_module(module: &ModuleSyntax) -> Result<HIRModule, SemanticError> {
    let input = ModuleSyntaxInput::new(0, module);
    let mut modules = check_modules_with_scraps(&[input], &[], &[])?;

    Ok(modules
        .pop()
        .expect("checking one module should produce one HIR module"))
}

/// Converts a parsed module into HIR using already-parsed literate scrap bodies.
///
/// `module_code_block_index` and the code-block indexes inside the parsed scrap
/// references are local to one source document. This mirrors the resolver's
/// first-slice scope while keeping driver-owned input grouping out of semantic
/// analysis.
pub fn check_module_with_scraps(
    module_code_block_index: usize,
    module: &ModuleSyntax,
    declaration_scrap_references: &[ParsedDeclarationScrapReference],
    statement_scrap_references: &[ParsedStatementScrapReference],
) -> Result<HIRModule, SemanticError> {
    let input = ModuleSyntaxInput::new(module_code_block_index, module);
    let mut modules = check_modules_with_scraps(
        &[input],
        declaration_scrap_references,
        statement_scrap_references,
    )?;

    Ok(modules
        .pop()
        .expect("checking one module should produce one HIR module"))
}

/// Converts parsed modules from one source-document scope into HIR.
///
/// Function names are bound across all supplied module chunks and declaration
/// scrap definitions, matching the first-slice module-scope duplicate-name
/// rule.
pub fn check_modules_with_scraps(
    modules: &[ModuleSyntaxInput<'_>],
    declaration_scrap_references: &[ParsedDeclarationScrapReference],
    statement_scrap_references: &[ParsedStatementScrapReference],
) -> Result<Vec<HIRModule>, SemanticError> {
    SemanticChecker::new(declaration_scrap_references, statement_scrap_references)
        .check_modules(modules)
}

/// Formats one HIR module as a simple debug tree.
///
/// The dump is intended for tests and early compiler debugging, not as a stable
/// interchange format.
pub fn dump_hir_module(module: &HIRModule) -> String {
    dump_hir_modules(std::slice::from_ref(module))
}

/// Formats HIR modules as a simple debug tree.
///
/// The dump is intentionally compact and follows HIR structure rather than
/// concrete syntax.
pub fn dump_hir_modules(modules: &[HIRModule]) -> String {
    let mut dumper = HIRTreeDumper::new();

    for module in modules {
        dumper.dump_module(module);
    }

    dumper.finish()
}

/// A parsed module chunk with its document-local code-block index.
#[derive(Clone, Copy, Debug)]
pub struct ModuleSyntaxInput<'syntax> {
    code_block_index: usize,
    module: &'syntax ModuleSyntax,
}

impl<'syntax> ModuleSyntaxInput<'syntax> {
    /// Creates a semantic checker input for one parsed module chunk.
    pub fn new(code_block_index: usize, module: &'syntax ModuleSyntax) -> Self {
        Self {
            code_block_index,
            module,
        }
    }

    /// Returns the document-local code-block index for this module chunk.
    pub fn code_block_index(self) -> usize {
        self.code_block_index
    }

    /// Returns the parsed module syntax.
    pub fn module(self) -> &'syntax ModuleSyntax {
        self.module
    }
}

/// Stable handle for a semantic type known to HIR.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TypeID(usize);

impl TypeID {
    /// A poisoned type used while semantic analysis recovers from an earlier error.
    pub const ERROR: Self = Self(usize::MAX);

    /// The first builtin primitive type supported by the semantic checker.
    pub const INT32: Self = Self(0);

    /// Returns the zero-based storage index for this type handle.
    pub fn index(self) -> usize {
        self.0
    }
}

impl DiagnosticDisplay for TypeID {
    fn fmt_diagnostic(&self, formatter: &mut DiagnosticFormatter<'_>) -> fmt::Result {
        match *self {
            TypeID::ERROR => formatter.write_str("<error>"),
            TypeID::INT32 => formatter.write_str("Int32"),
            TypeID(index) => formatter.write_fmt(format_args!("<type#{index}>")),
        }
    }
}

/// HIR for one parsed module after semantic checking.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRModule {
    span: Span,
    functions: Vec<HIRFunction>,
}

impl HIRModule {
    /// Returns the source span covered by this module.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns checked functions in source order.
    pub fn functions(&self) -> &[HIRFunction] {
        &self.functions
    }
}

/// HIR for a function declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRFunction {
    span: Span,
    name: String,
    name_span: Span,
    parameters: Vec<HIRParameter>,
    return_type: TypeID,
    body: HIRBlock,
}

impl HIRFunction {
    /// Returns the source span covered by this function declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the declared function name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the source span covered by the function name.
    pub fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns checked positional parameters in declaration order.
    pub fn parameters(&self) -> &[HIRParameter] {
        &self.parameters
    }

    /// Returns the checked function result type.
    pub fn return_type(&self) -> TypeID {
        self.return_type
    }

    /// Returns the checked function body.
    pub fn body(&self) -> &HIRBlock {
        &self.body
    }
}

/// HIR for a checked positional function parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRParameter {
    span: Span,
    name: String,
    name_span: Span,
    type_id: TypeID,
}

impl HIRParameter {
    /// Returns the source span covered by this parameter.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the internal parameter name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the source span covered by the parameter name.
    pub fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the checked parameter type.
    pub fn type_id(&self) -> TypeID {
        self.type_id
    }
}

/// HIR for a statement block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRBlock {
    span: Span,
    statements: Vec<HIRStatement>,
}

impl HIRBlock {
    /// Returns the source span covered by this block.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns checked statements in source order.
    pub fn statements(&self) -> &[HIRStatement] {
        &self.statements
    }
}

/// HIR for a checked statement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRStatement {
    /// A return statement checked against the surrounding function result type.
    Return(HIRReturnStatement),
    /// A statement-position scrap reference with checked definition bodies.
    ScrapReference(HIRStatementScrapReference),
}

impl HIRStatement {
    /// Returns the source span covered by this statement.
    pub fn span(&self) -> Span {
        match self {
            HIRStatement::Return(statement) => statement.span(),
            HIRStatement::ScrapReference(statement) => statement.span(),
        }
    }
}

/// HIR for a checked `return` statement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRReturnStatement {
    span: Span,
    expression: HIRExpression,
}

impl HIRReturnStatement {
    /// Returns the source span covered by this return statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the checked expression being returned.
    pub fn expression(&self) -> &HIRExpression {
        &self.expression
    }
}

/// HIR for a statement-position literate scrap reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRStatementScrapReference {
    span: Span,
    raw_name: String,
    definition_bodies: Vec<HIRBlock>,
}

impl HIRStatementScrapReference {
    /// Returns the source span covered by the scrap reference site.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact scrap name text from the reference site.
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }

    /// Returns checked statement bodies matched to this reference.
    pub fn definition_bodies(&self) -> &[HIRBlock] {
        &self.definition_bodies
    }
}

/// HIR for a checked expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRExpression {
    /// A poisoned expression produced after a recoverable semantic error.
    Error(HIRErrorExpression),
    /// An integer literal after a concrete type has been selected.
    IntegerLiteral(HIRIntegerLiteralExpression),
}

impl HIRExpression {
    /// Returns the source span covered by this expression.
    pub fn span(&self) -> Span {
        match self {
            HIRExpression::Error(expression) => expression.span(),
            HIRExpression::IntegerLiteral(expression) => expression.span(),
        }
    }

    /// Returns the semantic type of this expression.
    pub fn type_id(&self) -> TypeID {
        match self {
            HIRExpression::Error(expression) => expression.type_id(),
            HIRExpression::IntegerLiteral(expression) => expression.type_id(),
        }
    }
}

/// HIR for an expression whose source already produced a semantic diagnostic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRErrorExpression {
    span: Span,
    type_id: TypeID,
}

impl HIRErrorExpression {
    fn new(span: Span, type_id: TypeID) -> Self {
        Self { span, type_id }
    }

    fn with_type_id(self, type_id: TypeID) -> Self {
        Self { type_id, ..self }
    }

    /// Returns the source span covered by the poisoned expression.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the recovery type assigned to the poisoned expression.
    pub fn type_id(&self) -> TypeID {
        self.type_id
    }
}

/// HIR for a checked integer literal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRIntegerLiteralExpression {
    span: Span,
    text: String,
    type_id: TypeID,
}

impl HIRIntegerLiteralExpression {
    /// Returns the source span covered by this literal.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the literal spelling from source.
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Returns the semantic type selected for this literal.
    pub fn type_id(&self) -> TypeID {
        self.type_id
    }
}

/// Error returned when semantic analysis rejects parsed syntax.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SemanticError {
    diagnostics: Vec<Diagnostic>,
}

impl SemanticError {
    /// Returns structured diagnostics emitted by semantic analysis.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }
}

impl fmt::Display for SemanticError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.diagnostics.as_slice() {
            [] => formatter.write_str("semantic analysis failed"),
            [diagnostic] => write!(
                formatter,
                "semantic analysis failed: {}",
                diagnostic.message()
            ),
            diagnostics => write!(
                formatter,
                "semantic analysis failed with {} diagnostics",
                diagnostics.len()
            ),
        }
    }
}

impl Error for SemanticError {}

struct SemanticChecker<'scraps> {
    function_names: HashMap<String, Span>,
    diagnostics: Vec<Diagnostic>,
    declaration_scrap_references: &'scraps [ParsedDeclarationScrapReference],
    statement_scrap_references: &'scraps [ParsedStatementScrapReference],
}

impl<'scraps> SemanticChecker<'scraps> {
    fn new(
        declaration_scrap_references: &'scraps [ParsedDeclarationScrapReference],
        statement_scrap_references: &'scraps [ParsedStatementScrapReference],
    ) -> Self {
        Self {
            function_names: HashMap::new(),
            diagnostics: Vec::new(),
            declaration_scrap_references,
            statement_scrap_references,
        }
    }

    fn check_modules(
        mut self,
        modules: &[ModuleSyntaxInput<'_>],
    ) -> Result<Vec<HIRModule>, SemanticError> {
        let mut hir_modules = Vec::with_capacity(modules.len());

        for module in modules {
            let mut functions = Vec::new();

            self.check_declarations(
                module.code_block_index(),
                module.module().declarations(),
                &mut functions,
            );
            hir_modules.push(HIRModule {
                span: module.module().span(),
                functions,
            });
        }

        self.finish(hir_modules)
    }

    fn check_declarations(
        &mut self,
        code_block_index: usize,
        declarations: &[DeclarationSyntax],
        functions: &mut Vec<HIRFunction>,
    ) {
        for declaration in declarations {
            match declaration {
                DeclarationSyntax::Function(function) => {
                    let is_duplicate = self.record_function_name(function);
                    let checked_function = self.check_function(code_block_index, function);

                    if !is_duplicate {
                        if let Some(checked_function) = checked_function {
                            functions.push(checked_function);
                        }
                    }
                }
                DeclarationSyntax::ScrapReference(reference) => {
                    self.check_declaration_scrap_reference(code_block_index, reference, functions);
                }
            }
        }
    }

    fn finish<T>(self, value: T) -> Result<T, SemanticError> {
        if self.diagnostics.is_empty() {
            Ok(value)
        } else {
            Err(SemanticError {
                diagnostics: self.diagnostics,
            })
        }
    }

    fn record_function_name(&mut self, function: &FunctionDeclarationSyntax) -> bool {
        let name = function.name().text();

        if let Some(previous_span) = self.function_names.get(name).copied() {
            self.diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!("duplicate function `{name}`"),
                    Label::new(function.name().span(), "duplicate function name"),
                )
                .with_secondary_label(Label::new(previous_span, "first declared here")),
            );

            true
        } else {
            self.function_names
                .insert(name.to_owned(), function.name().span());

            false
        }
    }

    fn check_function(
        &mut self,
        code_block_index: usize,
        function: &FunctionDeclarationSyntax,
    ) -> Option<HIRFunction> {
        let return_type_clause = function.return_type();

        if return_type_clause.is_none() {
            self.diagnose_missing_return_type(function);
        }

        let parameters = self.check_parameters(function.parameters().parameters());
        let return_type = if let Some(return_type_clause) = return_type_clause {
            self.resolve_named_type(return_type_clause.type_name())
        } else {
            TypeID::ERROR
        };

        let body = self.check_block(code_block_index, function.body(), return_type)?;

        Some(HIRFunction {
            span: function.span(),
            name: function.name().text().to_owned(),
            name_span: function.name().span(),
            parameters,
            return_type,
            body,
        })
    }

    fn check_parameters(&mut self, parameters: &[ParameterSyntax]) -> Vec<HIRParameter> {
        let mut checked_parameters = Vec::with_capacity(parameters.len());

        for parameter in parameters {
            checked_parameters.push(self.check_parameter(parameter));
        }

        checked_parameters
    }

    fn check_parameter(&mut self, parameter: &ParameterSyntax) -> HIRParameter {
        let type_id = self.resolve_named_type(parameter.type_name());

        HIRParameter {
            span: parameter.span(),
            name: parameter.name().text().to_owned(),
            name_span: parameter.name().span(),
            type_id,
        }
    }

    fn resolve_named_type(&mut self, named_type: &NamedTypeSyntax) -> TypeID {
        let type_name = named_type.name().text();

        if type_name == "Int32" {
            return TypeID::INT32;
        }

        self.diagnostics.push(Diagnostic::new(
            Severity::Error,
            format!("unknown type `{type_name}`"),
            Label::new(named_type.span(), "type name is not in the builtin prelude"),
        ));

        TypeID::ERROR
    }

    fn diagnose_missing_return_type(&mut self, function: &FunctionDeclarationSyntax) {
        self.diagnostics.push(Diagnostic::new(
            Severity::Error,
            format!(
                "function `{}` must declare `-> Int32`",
                function.name().text()
            ),
            Label::new(function.name().span(), "missing explicit return type"),
        ));
    }

    fn check_block(
        &mut self,
        code_block_index: usize,
        block: &BlockSyntax,
        return_type: TypeID,
    ) -> Option<HIRBlock> {
        self.check_statement_slice(
            code_block_index,
            block.span(),
            block.statements(),
            return_type,
        )
    }

    fn check_statement_sequence(
        &mut self,
        code_block_index: usize,
        sequence: &StatementSequenceSyntax,
        return_type: TypeID,
    ) -> Option<HIRBlock> {
        self.check_statement_slice(
            code_block_index,
            sequence.span(),
            sequence.statements(),
            return_type,
        )
    }

    fn check_statement_slice(
        &mut self,
        code_block_index: usize,
        span: Span,
        statement_syntax: &[StatementSyntax],
        return_type: TypeID,
    ) -> Option<HIRBlock> {
        let diagnostics_before = self.diagnostics.len();
        let mut statements = Vec::new();

        for statement in statement_syntax {
            if let Some(statement) = self.check_statement(code_block_index, statement, return_type)
            {
                statements.push(statement);
            }
        }

        if self.diagnostics.len() == diagnostics_before {
            Some(HIRBlock { span, statements })
        } else {
            None
        }
    }

    fn check_statement(
        &mut self,
        code_block_index: usize,
        statement: &StatementSyntax,
        return_type: TypeID,
    ) -> Option<HIRStatement> {
        match statement {
            StatementSyntax::Return(statement) => Some(HIRStatement::Return(
                self.check_return_statement(statement, return_type),
            )),
            StatementSyntax::ScrapReference(reference) => self
                .check_statement_scrap_reference(code_block_index, reference, return_type)
                .map(HIRStatement::ScrapReference),
        }
    }

    fn check_declaration_scrap_reference(
        &mut self,
        code_block_index: usize,
        reference: &ScrapReferenceSyntax,
        functions: &mut Vec<HIRFunction>,
    ) {
        let Some(parsed_reference) =
            self.parsed_declaration_scrap_reference(code_block_index, reference)
        else {
            self.diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!(
                    "unresolved declaration scrap reference `{}`",
                    reference.raw_name()
                ),
                Label::new(
                    reference.span(),
                    "semantic analysis needs parsed declaration definitions",
                ),
            ));

            return;
        };

        let definition_modules = parsed_reference.definition_modules().to_vec();

        for definition in definition_modules {
            self.check_declarations(
                definition.code_block_index(),
                definition.body().declarations(),
                functions,
            );
        }
    }

    fn check_statement_scrap_reference(
        &mut self,
        code_block_index: usize,
        reference: &ScrapReferenceStatementSyntax,
        return_type: TypeID,
    ) -> Option<HIRStatementScrapReference> {
        let Some(parsed_reference) =
            self.parsed_statement_scrap_reference(code_block_index, reference)
        else {
            self.diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!(
                    "unresolved statement scrap reference `{}`",
                    reference.reference().raw_name()
                ),
                Label::new(
                    reference.span(),
                    "semantic analysis needs parsed statement definitions",
                ),
            ));

            return None;
        };
        let diagnostics_before = self.diagnostics.len();
        let definition_bodies = parsed_reference.definition_bodies().to_vec();
        let mut checked_bodies = Vec::with_capacity(definition_bodies.len());

        for definition in definition_bodies {
            if let Some(body) = self.check_statement_sequence(
                definition.code_block_index(),
                definition.body(),
                return_type,
            ) {
                checked_bodies.push(body);
            }
        }

        if self.diagnostics.len() == diagnostics_before {
            Some(HIRStatementScrapReference {
                span: reference.span(),
                raw_name: reference.reference().raw_name().to_owned(),
                definition_bodies: checked_bodies,
            })
        } else {
            None
        }
    }

    fn parsed_declaration_scrap_reference(
        &self,
        code_block_index: usize,
        reference: &ScrapReferenceSyntax,
    ) -> Option<&ParsedDeclarationScrapReference> {
        self.declaration_scrap_references
            .iter()
            .find(|parsed_reference| {
                parsed_reference.reference_code_block_index() == code_block_index
                    && parsed_reference.reference().token().token_index()
                        == reference.token().token_index()
            })
    }

    fn parsed_statement_scrap_reference(
        &self,
        code_block_index: usize,
        reference: &ScrapReferenceStatementSyntax,
    ) -> Option<&ParsedStatementScrapReference> {
        self.statement_scrap_references
            .iter()
            .find(|parsed_reference| {
                parsed_reference.reference_code_block_index() == code_block_index
                    && parsed_reference
                        .reference()
                        .reference()
                        .token()
                        .token_index()
                        == reference.reference().token().token_index()
            })
    }

    fn check_return_statement(
        &mut self,
        statement: &ReturnStatementSyntax,
        return_type: TypeID,
    ) -> HIRReturnStatement {
        let expression = if let Some(expression) = statement.expression() {
            self.check_expression(expression, return_type)
        } else {
            self.check_missing_return_expression(statement, return_type)
        };

        HIRReturnStatement {
            span: statement.span(),
            expression,
        }
    }

    fn check_missing_return_expression(
        &mut self,
        statement: &ReturnStatementSyntax,
        return_type: TypeID,
    ) -> HIRExpression {
        if return_type != TypeID::ERROR {
            self.diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!(
                    "return statement must return `{}`",
                    format_diagnostic_display(&return_type)
                ),
                Label::new(statement.return_token().span(), "missing returned value"),
            ));
        }

        HIRExpression::Error(HIRErrorExpression::new(
            statement.return_token().span(),
            return_type,
        ))
    }

    fn check_expression(
        &mut self,
        expression: &ExpressionSyntax,
        expected_type: TypeID,
    ) -> HIRExpression {
        let expression = self.pre_check_expression(expression);

        self.coerce_intermediate_expression(expression, expected_type)
    }

    fn pre_check_expression(&mut self, expression: &ExpressionSyntax) -> IntermediateExpression {
        match expression {
            ExpressionSyntax::IntegerLiteral(expression) => {
                IntermediateExpression::IntegerLiteral {
                    span: expression.span(),
                    text: expression.token().text().to_owned(),
                }
            }
            ExpressionSyntax::StringLiteral(expression) => IntermediateExpression::StringLiteral {
                span: expression.span(),
            },
            ExpressionSyntax::Identifier(expression) => {
                self.diagnose_unknown_name(expression);
                IntermediateExpression::Error(HIRErrorExpression::new(
                    expression.span(),
                    TypeID::ERROR,
                ))
            }
            ExpressionSyntax::Call(expression) => {
                self.diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    "function calls are not supported by this semantic slice",
                    Label::new(expression.span(), "unsupported call expression"),
                ));

                IntermediateExpression::Error(HIRErrorExpression::new(
                    expression.span(),
                    TypeID::ERROR,
                ))
            }
        }
    }

    fn coerce_intermediate_expression(
        &mut self,
        expression: IntermediateExpression,
        expected_type: TypeID,
    ) -> HIRExpression {
        if expected_type == TypeID::ERROR {
            return HIRExpression::Error(HIRErrorExpression::new(expression.span(), TypeID::ERROR));
        }

        match expression {
            IntermediateExpression::IntegerLiteral { span, text } => {
                HIRExpression::IntegerLiteral(HIRIntegerLiteralExpression {
                    span,
                    text,
                    type_id: expected_type,
                })
            }
            IntermediateExpression::StringLiteral { span } => {
                self.diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "expected `{}`, found string literal",
                        format_diagnostic_display(&expected_type)
                    ),
                    Label::new(span, "expression has the wrong type"),
                ));

                HIRExpression::Error(HIRErrorExpression::new(span, expected_type))
            }
            IntermediateExpression::Error(expression) => {
                HIRExpression::Error(expression.with_type_id(expected_type))
            }
        }
    }

    fn diagnose_unknown_name(&mut self, expression: &IdentifierExpressionSyntax) {
        self.diagnostics.push(Diagnostic::new(
            Severity::Error,
            format!("unknown name `{}`", expression.name().text()),
            Label::new(expression.span(), "name is not bound in this scope"),
        ));
    }
}

enum IntermediateExpression {
    Error(HIRErrorExpression),
    IntegerLiteral { span: Span, text: String },
    StringLiteral { span: Span },
}

impl IntermediateExpression {
    fn span(&self) -> Span {
        match self {
            IntermediateExpression::Error(expression) => expression.span(),
            IntermediateExpression::IntegerLiteral { span, .. }
            | IntermediateExpression::StringLiteral { span } => *span,
        }
    }
}

struct HIRTreeDumper {
    output: String,
    indent: usize,
}

impl HIRTreeDumper {
    fn new() -> Self {
        Self {
            output: String::new(),
            indent: 0,
        }
    }

    fn finish(self) -> String {
        self.output
    }

    fn dump_module(&mut self, module: &HIRModule) {
        self.line("module");
        self.indented(|dumper| {
            for function in module.functions() {
                dumper.dump_function(function);
            }
        });
    }

    fn dump_function(&mut self, function: &HIRFunction) {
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
        self.indented(|dumper| dumper.dump_block(function.body()));
    }

    fn dump_block(&mut self, block: &HIRBlock) {
        self.line("block");
        self.indented(|dumper| {
            for statement in block.statements() {
                dumper.dump_statement(statement);
            }
        });
    }

    fn dump_statement(&mut self, statement: &HIRStatement) {
        match statement {
            HIRStatement::Return(statement) => self.dump_return_statement(statement),
            HIRStatement::ScrapReference(statement) => self.dump_scrap_reference(statement),
        }
    }

    fn dump_return_statement(&mut self, statement: &HIRReturnStatement) {
        self.line("return");
        self.indented(|dumper| dumper.dump_expression(statement.expression()));
    }

    fn dump_scrap_reference(&mut self, statement: &HIRStatementScrapReference) {
        self.line(format_args!("statement scrap `{}`", statement.raw_name()));
        self.indented(|dumper| {
            for body in statement.definition_bodies() {
                dumper.line("definition body");
                dumper.indented(|dumper| dumper.dump_block(body));
            }
        });
    }

    fn dump_expression(&mut self, expression: &HIRExpression) {
        match expression {
            HIRExpression::Error(expression) => self.line(format_args!(
                "error : {}",
                format_diagnostic_display(&expression.type_id())
            )),
            HIRExpression::IntegerLiteral(expression) => self.line(format_args!(
                "integer {} : {}",
                expression.text(),
                format_diagnostic_display(&expression.type_id())
            )),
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

#[cfg(test)]
mod tests {
    use super::*;
    use lace_literate::{DocumentCodeBlock, TokenRange};
    use lace_source::{BytePosition, SourceManager};

    #[test]
    fn check_module_builds_hir_for_return_zero() {
        let module = parse_module("func main() -> Int32\n{\n    return 0\n}\n");

        let hir_module = check_module(&module).expect("module should pass semantic analysis");

        assert_eq!(hir_module.functions().len(), 1);

        let function = &hir_module.functions()[0];

        assert_eq!(function.name(), "main");
        assert!(function.parameters().is_empty());
        assert_eq!(function.return_type(), TypeID::INT32);
        assert_eq!(function.body().statements().len(), 1);

        let HIRStatement::Return(statement) = &function.body().statements()[0] else {
            panic!("function body should contain a checked return");
        };
        let HIRExpression::IntegerLiteral(expression) = statement.expression() else {
            panic!("return expression should be a checked integer literal");
        };

        assert_eq!(expression.text(), "0");
        assert_eq!(expression.type_id(), TypeID::INT32);
    }

    #[test]
    fn check_module_records_function_parameters() {
        let module = parse_module(
            "func ignored(value: Int32) -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        );

        let hir_module = check_module(&module).expect("module should pass semantic analysis");
        let function = &hir_module.functions()[0];

        assert_eq!(function.parameters().len(), 1);

        let parameter = &function.parameters()[0];

        assert_eq!(parameter.name(), "value");
        assert_eq!(parameter.type_id(), TypeID::INT32);
    }

    #[test]
    fn rejects_unknown_parameter_type() {
        let module = parse_module(
            "func ignored(value: Mystery) -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        );

        let error = check_module(&module).expect_err("unknown parameter type should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(error.diagnostics()[0].message(), "unknown type `Mystery`");
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "type name is not in the builtin prelude"
        );
    }

    #[test]
    fn rejects_duplicate_function_names() {
        let module = parse_module(
            "func main() -> Int32\n\
             {\n\
                 return 0\n\
             }\n\
             func main() -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        );

        let error = check_module(&module).expect_err("duplicate functions should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "duplicate function `main`"
        );
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "duplicate function name"
        );
        assert_eq!(
            error.diagnostics()[0].secondary_labels()[0].message(),
            "first declared here"
        );
    }

    #[test]
    fn requires_explicit_int32_return_type() {
        let module = parse_module("func main()\n{\n    return 0\n}\n");

        let error = check_module(&module).expect_err("missing return type should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "function `main` must declare `-> Int32`"
        );
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "missing explicit return type"
        );
    }

    #[test]
    fn rejects_unknown_return_type() {
        let module = parse_module("func main() -> Number\n{\n    return 0\n}\n");

        let error = check_module(&module).expect_err("unknown return type should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(error.diagnostics()[0].message(), "unknown type `Number`");
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "type name is not in the builtin prelude"
        );
    }

    #[test]
    fn unknown_return_type_does_not_suppress_independent_body_diagnostics() {
        let module = parse_module("func main() -> Number\n{\n    return answer\n}\n");

        let error = check_module(&module).expect_err("unknown return type and name should fail");

        assert_eq!(error.diagnostics().len(), 2);
        assert_eq!(error.diagnostics()[0].message(), "unknown type `Number`");
        assert_eq!(error.diagnostics()[1].message(), "unknown name `answer`");
    }

    #[test]
    fn poisoned_return_type_suppresses_expression_mismatch_cascade() {
        let module = parse_module("func main() -> Number\n{\n    return \"hello\"\n}\n");

        let error = check_module(&module).expect_err("unknown return type should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(error.diagnostics()[0].message(), "unknown type `Number`");
    }

    #[test]
    fn missing_return_type_does_not_suppress_independent_body_diagnostics() {
        let module = parse_module("func main()\n{\n    return answer\n}\n");

        let error = check_module(&module).expect_err("missing return type and name should fail");

        assert_eq!(error.diagnostics().len(), 2);
        assert_eq!(
            error.diagnostics()[0].message(),
            "function `main` must declare `-> Int32`"
        );
        assert_eq!(error.diagnostics()[1].message(), "unknown name `answer`");
    }

    #[test]
    fn missing_return_type_suppresses_expression_mismatch_cascade() {
        let module = parse_module("func main()\n{\n    return \"hello\"\n}\n");

        let error = check_module(&module).expect_err("missing return type should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "function `main` must declare `-> Int32`"
        );
    }

    #[test]
    fn rejects_missing_return_value() {
        let module = parse_module("func main() -> Int32\n{\n    return\n}\n");

        let error = check_module(&module).expect_err("missing return value should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "return statement must return `Int32`"
        );
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "missing returned value"
        );
    }

    #[test]
    fn missing_return_value_does_not_suppress_later_body_diagnostics() {
        let module = parse_module(
            "func main() -> Int32\n\
             {\n\
                 return\n\
                 return answer\n\
             }\n",
        );

        let error = check_module(&module).expect_err("missing return and unknown name should fail");

        assert_eq!(error.diagnostics().len(), 2);
        assert_eq!(
            error.diagnostics()[0].message(),
            "return statement must return `Int32`"
        );
        assert_eq!(error.diagnostics()[1].message(), "unknown name `answer`");
    }

    #[test]
    fn missing_return_value_recovers_as_error_expression() {
        let module = parse_module("func main() -> Int32\n{\n    return\n}\n");
        let statement = first_return_statement(&module);
        let mut checker = SemanticChecker::new(&[], &[]);

        let checked_statement = checker.check_return_statement(statement, TypeID::INT32);

        assert_eq!(checker.diagnostics.len(), 1);
        assert_eq!(
            checker.diagnostics[0].message(),
            "return statement must return `Int32`"
        );

        let HIRExpression::Error(error_expression) = checked_statement.expression() else {
            panic!("missing return value should recover as a HIR error expression");
        };

        assert_eq!(error_expression.span(), statement.return_token().span());
        assert_eq!(error_expression.type_id(), TypeID::INT32);
    }

    #[test]
    fn rejects_unknown_identifier_return_expression() {
        let module = parse_module("func main() -> Int32\n{\n    return answer\n}\n");

        let error = check_module(&module).expect_err("unknown return name should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(error.diagnostics()[0].message(), "unknown name `answer`");
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "name is not bound in this scope"
        );
    }

    #[test]
    fn unknown_identifier_expression_recovers_as_expected_type() {
        let module = parse_module("func main() -> Int32\n{\n    return answer\n}\n");
        let expression = first_return_expression(&module);
        let mut checker = SemanticChecker::new(&[], &[]);

        let checked_expression = checker.check_expression(expression, TypeID::INT32);

        assert_eq!(checker.diagnostics.len(), 1);
        assert_eq!(checker.diagnostics[0].message(), "unknown name `answer`");

        let HIRExpression::Error(error_expression) = checked_expression else {
            panic!("unknown identifier should recover as a HIR error expression");
        };

        assert_eq!(error_expression.span(), expression.span());
        assert_eq!(error_expression.type_id(), TypeID::INT32);
    }

    #[test]
    fn mismatched_expression_recovers_as_expected_type() {
        let module = parse_module("func main() -> Int32\n{\n    return \"hello\"\n}\n");
        let expression = first_return_expression(&module);
        let mut checker = SemanticChecker::new(&[], &[]);

        let checked_expression = checker.check_expression(expression, TypeID::INT32);

        assert_eq!(checker.diagnostics.len(), 1);
        assert_eq!(
            checker.diagnostics[0].message(),
            "expected `Int32`, found string literal"
        );

        let HIRExpression::Error(error_expression) = checked_expression else {
            panic!("type mismatch should recover as a HIR error expression");
        };

        assert_eq!(error_expression.span(), expression.span());
        assert_eq!(error_expression.type_id(), TypeID::INT32);
    }

    #[test]
    fn type_id_formats_for_diagnostics() {
        assert_eq!(format_diagnostic_display(&TypeID::ERROR), "<error>");
        assert_eq!(format_diagnostic_display(&TypeID::INT32), "Int32");
    }

    #[test]
    fn dumps_direct_return_hir_tree() {
        let module = parse_module("func main() -> Int32\n{\n    return 0\n}\n");
        let hir_module = check_module(&module).expect("module should pass semantic analysis");

        assert_eq!(
            dump_hir_module(&hir_module),
            "module\n  function main -> Int32\n    block\n      return\n        integer 0 : Int32\n"
        );
    }

    #[test]
    fn declaration_scraps_contribute_checked_functions() {
        let parsed = parse_source_with_scraps(
            "<<module declarations>>\n\
             <<module declarations>>=\n\
             func helper() -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        );

        let hir_module = check_module_with_scraps(
            0,
            &parsed.module,
            &parsed.declaration_scraps,
            &parsed.statement_scraps,
        )
        .expect("declaration scrap definitions should pass semantic analysis");

        assert_eq!(hir_module.functions().len(), 1);
        assert_eq!(hir_module.functions()[0].name(), "helper");
    }

    #[test]
    fn statement_scraps_preserve_checked_definition_bodies() {
        let parsed = parse_source_with_scraps(
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n\
             <<program body>>=\n\
                 return 0\n",
        );

        let hir_module = check_module_with_scraps(
            0,
            &parsed.module,
            &parsed.declaration_scraps,
            &parsed.statement_scraps,
        )
        .expect("statement scrap definitions should pass semantic analysis");
        let function = &hir_module.functions()[0];

        assert_eq!(function.body().statements().len(), 1);

        let HIRStatement::ScrapReference(reference) = &function.body().statements()[0] else {
            panic!("function body should preserve the statement scrap reference");
        };

        assert_eq!(reference.raw_name(), "program body");
        assert_eq!(reference.definition_bodies().len(), 1);
        assert_eq!(reference.definition_bodies()[0].statements().len(), 1);

        let HIRStatement::Return(statement) = &reference.definition_bodies()[0].statements()[0]
        else {
            panic!("scrap definition body should contain a checked return");
        };
        let HIRExpression::IntegerLiteral(expression) = statement.expression() else {
            panic!("return expression should be a checked integer literal");
        };

        assert_eq!(expression.text(), "0");
        assert_eq!(expression.type_id(), TypeID::INT32);
    }

    #[test]
    fn dumps_statement_scrap_definition_bodies() {
        let parsed = parse_source_with_scraps(
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n\
             <<program body>>=\n\
                 return 0\n",
        );
        let hir_module = check_module_with_scraps(
            0,
            &parsed.module,
            &parsed.declaration_scraps,
            &parsed.statement_scraps,
        )
        .expect("statement scrap definitions should pass semantic analysis");

        assert_eq!(
            dump_hir_module(&hir_module),
            "module\n  function main -> Int32\n    block\n      statement scrap `program body`\n        definition body\n          block\n            return\n              integer 0 : Int32\n"
        );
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

    fn first_return_expression(module: &ModuleSyntax) -> &ExpressionSyntax {
        first_return_statement(module)
            .expression()
            .expect("return statement should contain an expression")
    }

    fn first_return_statement(module: &ModuleSyntax) -> &ReturnStatementSyntax {
        let DeclarationSyntax::Function(function) = &module.declarations()[0] else {
            panic!("module should start with a function declaration");
        };
        let StatementSyntax::Return(statement) = &function.body().statements()[0] else {
            panic!("function body should start with a return statement");
        };

        statement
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
