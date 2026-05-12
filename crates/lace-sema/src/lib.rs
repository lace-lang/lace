#![allow(
    clippy::upper_case_acronyms,
    reason = "HIR and ID are repository-wide spellings for compiler acronyms."
)]

use std::collections::HashMap;
use std::error::Error;
use std::fmt;

use lace_diagnostics::{
    format_diagnostic_display, Diagnostic, DiagnosticDisplay, DiagnosticFormatter, Label, Severity,
};
use lace_source::Span;
use lace_syntax::{
    BlockSyntax, DeclarationSyntax, ExpressionSyntax, FunctionDeclarationSyntax,
    IdentifierExpressionSyntax, ModuleSyntax, NamedTypeSyntax, ReturnStatementSyntax,
    StatementSyntax,
};

/// Converts a parsed module into HIR after the first semantic checks.
///
/// The first semantic slice supports direct function declarations with explicit
/// `-> Int32` return types and `return 0` style function bodies. Literate scrap
/// references should be resolved and parsed by a higher layer before this API is
/// asked to check their contents.
pub fn check_module(module: &ModuleSyntax) -> Result<HIRModule, SemanticError> {
    SemanticChecker::new().check_module(module)
}

/// Stable handle for a semantic type known to HIR.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TypeID(usize);

impl TypeID {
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

    /// Returns the checked function result type.
    pub fn return_type(&self) -> TypeID {
        self.return_type
    }

    /// Returns the checked function body.
    pub fn body(&self) -> &HIRBlock {
        &self.body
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
}

impl HIRStatement {
    /// Returns the source span covered by this statement.
    pub fn span(&self) -> Span {
        match self {
            HIRStatement::Return(statement) => statement.span(),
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

/// HIR for a checked expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRExpression {
    /// An integer literal after a concrete type has been selected.
    IntegerLiteral(HIRIntegerLiteralExpression),
}

impl HIRExpression {
    /// Returns the source span covered by this expression.
    pub fn span(&self) -> Span {
        match self {
            HIRExpression::IntegerLiteral(expression) => expression.span(),
        }
    }

    /// Returns the semantic type of this expression.
    pub fn type_id(&self) -> TypeID {
        match self {
            HIRExpression::IntegerLiteral(expression) => expression.type_id(),
        }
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

struct SemanticChecker {
    function_names: HashMap<String, Span>,
    diagnostics: Vec<Diagnostic>,
}

impl SemanticChecker {
    fn new() -> Self {
        Self {
            function_names: HashMap::new(),
            diagnostics: Vec::new(),
        }
    }

    fn check_module(mut self, module: &ModuleSyntax) -> Result<HIRModule, SemanticError> {
        let mut functions = Vec::new();

        for declaration in module.declarations() {
            match declaration {
                DeclarationSyntax::Function(function) => {
                    let is_duplicate = self.record_function_name(function);
                    let checked_function = self.check_function(function);

                    if !is_duplicate {
                        if let Some(checked_function) = checked_function {
                            functions.push(checked_function);
                        }
                    }
                }
                DeclarationSyntax::ScrapReference(reference) => {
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
                }
            }
        }

        let hir_module = HIRModule {
            span: module.span(),
            functions,
        };

        self.finish(hir_module)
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

    fn check_function(&mut self, function: &FunctionDeclarationSyntax) -> Option<HIRFunction> {
        let Some(return_type_clause) = function.return_type() else {
            self.diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!(
                    "function `{}` must declare `-> Int32`",
                    function.name().text()
                ),
                Label::new(function.name().span(), "missing explicit return type"),
            ));

            return None;
        };

        let return_type = self.resolve_named_type(return_type_clause.type_name())?;
        let body = self.check_block(function.body(), return_type)?;

        Some(HIRFunction {
            span: function.span(),
            name: function.name().text().to_owned(),
            name_span: function.name().span(),
            return_type,
            body,
        })
    }

    fn resolve_named_type(&mut self, named_type: &NamedTypeSyntax) -> Option<TypeID> {
        let type_name = named_type.name().text();

        if type_name == "Int32" {
            return Some(TypeID::INT32);
        }

        self.diagnostics.push(Diagnostic::new(
            Severity::Error,
            format!("unknown type `{type_name}`"),
            Label::new(named_type.span(), "type name is not in the builtin prelude"),
        ));

        None
    }

    fn check_block(&mut self, block: &BlockSyntax, return_type: TypeID) -> Option<HIRBlock> {
        let diagnostics_before = self.diagnostics.len();
        let mut statements = Vec::new();

        for statement in block.statements() {
            if let Some(statement) = self.check_statement(statement, return_type) {
                statements.push(statement);
            }
        }

        if self.diagnostics.len() == diagnostics_before {
            Some(HIRBlock {
                span: block.span(),
                statements,
            })
        } else {
            None
        }
    }

    fn check_statement(
        &mut self,
        statement: &StatementSyntax,
        return_type: TypeID,
    ) -> Option<HIRStatement> {
        match statement {
            StatementSyntax::Return(statement) => self
                .check_return_statement(statement, return_type)
                .map(HIRStatement::Return),
            StatementSyntax::ScrapReference(reference) => {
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

                None
            }
        }
    }

    fn check_return_statement(
        &mut self,
        statement: &ReturnStatementSyntax,
        return_type: TypeID,
    ) -> Option<HIRReturnStatement> {
        let Some(expression) = statement.expression() else {
            self.diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!(
                    "return statement must return `{}`",
                    format_diagnostic_display(&return_type)
                ),
                Label::new(statement.return_token().span(), "missing returned value"),
            ));

            return None;
        };
        let expression = self.check_expression(expression, return_type)?;

        Some(HIRReturnStatement {
            span: statement.span(),
            expression,
        })
    }

    fn check_expression(
        &mut self,
        expression: &ExpressionSyntax,
        expected_type: TypeID,
    ) -> Option<HIRExpression> {
        let expression = self.pre_check_expression(expression)?;

        self.coerce_intermediate_expression(expression, expected_type)
    }

    fn pre_check_expression(
        &mut self,
        expression: &ExpressionSyntax,
    ) -> Option<IntermediateExpression> {
        match expression {
            ExpressionSyntax::IntegerLiteral(expression) => {
                Some(IntermediateExpression::IntegerLiteral {
                    span: expression.span(),
                    text: expression.token().text().to_owned(),
                })
            }
            ExpressionSyntax::StringLiteral(expression) => {
                Some(IntermediateExpression::StringLiteral {
                    span: expression.span(),
                })
            }
            ExpressionSyntax::Identifier(expression) => {
                self.diagnose_unknown_name(expression);
                None
            }
            ExpressionSyntax::Call(expression) => {
                self.diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    "function calls are not supported by this semantic slice",
                    Label::new(expression.span(), "unsupported call expression"),
                ));

                None
            }
        }
    }

    fn coerce_intermediate_expression(
        &mut self,
        expression: IntermediateExpression,
        expected_type: TypeID,
    ) -> Option<HIRExpression> {
        match expression {
            IntermediateExpression::IntegerLiteral { span, text } => {
                Some(HIRExpression::IntegerLiteral(HIRIntegerLiteralExpression {
                    span,
                    text,
                    type_id: expected_type,
                }))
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

                None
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
    IntegerLiteral { span: Span, text: String },
    StringLiteral { span: Span },
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_literate::TokenRange;
    use lace_source::{BytePosition, SourceManager};

    #[test]
    fn check_module_builds_hir_for_return_zero() {
        let module = parse_module("func main() -> Int32\n{\n    return 0\n}\n");

        let hir_module = check_module(&module).expect("module should pass semantic analysis");

        assert_eq!(hir_module.functions().len(), 1);

        let function = &hir_module.functions()[0];

        assert_eq!(function.name(), "main");
        assert_eq!(function.return_type(), TypeID::INT32);
        assert_eq!(function.body().statements().len(), 1);

        let HIRStatement::Return(statement) = &function.body().statements()[0];
        let HIRExpression::IntegerLiteral(expression) = statement.expression();

        assert_eq!(expression.text(), "0");
        assert_eq!(expression.type_id(), TypeID::INT32);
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
    fn type_id_formats_for_diagnostics() {
        assert_eq!(format_diagnostic_display(&TypeID::INT32), "Int32");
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
}
