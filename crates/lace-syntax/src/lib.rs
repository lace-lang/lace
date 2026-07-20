use std::collections::HashMap;
use std::error::Error;
use std::fmt;

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_lex::{LexedCodeBlock, LexemeKind, TokenKind, TriviaKind};
use lace_literate::{ResolvedScrapGraph, TokenRange};
use lace_source::{BytePosition, Span};

/// A token preserved in parser output with its source identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SyntaxToken {
    origin: SyntaxTokenOrigin,
    kind: TokenKind,
    text: String,
    span: Span,
}

/// The exact fragment of one maximal-munch lexical token used by the parser.
///
/// Most syntax tokens cover their entire lexical token.  An angle delimiter
/// may instead cover one byte of an operator such as `<>` or `>>`; retaining both the
/// lexical index and byte range makes that contextual split lossless.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SyntaxTokenOrigin {
    lexical_token_index: usize,
    fragment_start: usize,
    fragment_end: usize,
}

impl SyntaxTokenOrigin {
    /// Returns the zero-based index of the containing lexical token.
    pub fn lexical_token_index(self) -> usize {
        self.lexical_token_index
    }

    /// Returns the inclusive byte offset of this fragment within its token.
    pub fn fragment_start(self) -> usize {
        self.fragment_start
    }

    /// Returns the exclusive byte offset of this fragment within its token.
    pub fn fragment_end(self) -> usize {
        self.fragment_end
    }
}

impl SyntaxToken {
    /// Returns the containing lexical token's zero-based index.
    ///
    /// Contextually split angle brackets can share this index.  Use
    /// [`Self::origin`] when the exact fragment matters.
    pub fn token_index(&self) -> usize {
        self.origin.lexical_token_index()
    }

    /// Returns this token's exact origin within a maximal-munch lexical token.
    pub fn origin(&self) -> SyntaxTokenOrigin {
        self.origin
    }

    /// Returns the lexical token kind.
    pub fn kind(&self) -> &TokenKind {
        &self.kind
    }

    /// Returns the exact token spelling.
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Returns the source span covered by this token.
    pub fn span(&self) -> Span {
        self.span
    }
}

/// Concrete syntax for a module chunk.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleSyntax {
    span: Span,
    declarations: Vec<DeclarationSyntax>,
}

impl ModuleSyntax {
    /// Returns the source span covered by the parsed module chunk.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns top-level declarations in source order.
    pub fn declarations(&self) -> &[DeclarationSyntax] {
        &self.declarations
    }
}

/// A top-level declaration syntax node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclarationSyntax {
    /// An `alias` declaration.
    Alias(Box<AliasDeclarationSyntax>),
    /// A `func` declaration.
    Function(Box<FunctionDeclarationSyntax>),
    /// An `interface` declaration.
    Interface(Box<InterfaceDeclarationSyntax>),
    /// An `implement` declaration.
    Implementation(Box<ImplementationDeclarationSyntax>),
    /// A declaration-position literate scrap reference.
    ScrapReference(ScrapReferenceSyntax),
}

impl DeclarationSyntax {
    /// Returns the source span covered by this declaration.
    pub fn span(&self) -> Span {
        match self {
            DeclarationSyntax::Alias(alias) => alias.span(),
            DeclarationSyntax::Function(function) => function.span(),
            DeclarationSyntax::Interface(interface) => interface.span(),
            DeclarationSyntax::Implementation(implementation) => implementation.span(),
            DeclarationSyntax::ScrapReference(reference) => reference.span(),
        }
    }
}

/// Concrete syntax for a transparent compile-time alias declaration.
///
/// Both the optional annotation and the initializer use the ordinary
/// expression grammar.  Syntax therefore records what the author wrote
/// without deciding whether either expression denotes a type or another
/// compile-time value; semantic checking owns those category judgments.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AliasDeclarationSyntax {
    span: Span,
    alias_token: SyntaxToken,
    name: SyntaxToken,
    annotation: Option<ColonAnnotationSyntax>,
    equals: SyntaxToken,
    value: ExpressionSyntax,
    terminator: DeclarationTerminatorSyntax,
}

impl AliasDeclarationSyntax {
    /// Returns the source span covered by this alias declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the `alias` introducer token.
    pub fn alias_token(&self) -> &SyntaxToken {
        &self.alias_token
    }

    /// Returns the name introduced by the declaration.
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the optional contextual type annotation.
    pub fn annotation(&self) -> Option<&ColonAnnotationSyntax> {
        self.annotation.as_ref()
    }

    /// Returns the `=` token separating the declaration head and value.
    pub fn equals(&self) -> &SyntaxToken {
        &self.equals
    }

    /// Returns the ordinary expression bound to the alias name.
    pub fn value(&self) -> &ExpressionSyntax {
        &self.value
    }

    /// Returns how the declaration was terminated.
    pub fn terminator(&self) -> &DeclarationTerminatorSyntax {
        &self.terminator
    }
}

/// Concrete syntax for a `: expression` attached to a binding.
///
/// The expression uses the ordinary expression grammar.  This node records
/// only the colon form; it does not decide whether the expression denotes a
/// type, an interface constructor used as conformance sugar, or another
/// contextual entity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ColonAnnotationSyntax {
    span: Span,
    colon: SyntaxToken,
    expression: ExpressionSyntax,
}

impl ColonAnnotationSyntax {
    /// Returns the source span covered by this annotation.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the leading `:` token.
    pub fn colon(&self) -> &SyntaxToken {
        &self.colon
    }

    /// Returns the ordinary expression that supplies the annotation.
    pub fn expression(&self) -> &ExpressionSyntax {
        &self.expression
    }
}

/// Syntax that terminates a declaration-shaped form without an enclosed body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclarationTerminatorSyntax {
    /// An explicit semicolon token.
    Semicolon(SyntaxToken),
    /// An implicit terminator at a line break, closing brace, or end of input.
    Implicit,
}

impl DeclarationTerminatorSyntax {
    /// Returns the explicit semicolon token, if present.
    pub fn semicolon(&self) -> Option<&SyntaxToken> {
        match self {
            DeclarationTerminatorSyntax::Semicolon(token) => Some(token),
            DeclarationTerminatorSyntax::Implicit => None,
        }
    }
}

/// The callable signature shared by definitions and interface requirements.
///
/// A signature deliberately stops before the construct-specific completion:
/// an ordinary declaration owns a statement body, while an interface
/// requirement owns only a declaration terminator. Keeping that distinction
/// in the CST prevents bodyless functions from leaking into ordinary source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionSignatureSyntax {
    span: Span,
    func_token: SyntaxToken,
    name: SyntaxToken,
    generic_parameters: Option<GenericParameterClauseSyntax>,
    parameters: ParameterListSyntax,
    return_type: Option<ReturnTypeClauseSyntax>,
    where_clause: Option<WhereClauseSyntax>,
}

impl FunctionSignatureSyntax {
    /// Returns the source span covered by the callable signature.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the `func` introducer token.
    pub fn func_token(&self) -> &SyntaxToken {
        &self.func_token
    }

    /// Returns the declared callable name.
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the generic parameter clause, if one was written.
    pub fn generic_parameters(&self) -> Option<&GenericParameterClauseSyntax> {
        self.generic_parameters.as_ref()
    }

    /// Returns the parameter list syntax.
    pub fn parameters(&self) -> &ParameterListSyntax {
        &self.parameters
    }

    /// Returns the explicit return type clause, if one was written.
    pub fn return_type(&self) -> Option<&ReturnTypeClauseSyntax> {
        self.return_type.as_ref()
    }

    /// Returns the trailing generic constraints, if any were written.
    pub fn where_clause(&self) -> Option<&WhereClauseSyntax> {
        self.where_clause.as_ref()
    }
}

/// Concrete syntax for a complete function definition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionDeclarationSyntax {
    span: Span,
    signature: FunctionSignatureSyntax,
    body: BlockSyntax,
}

impl FunctionDeclarationSyntax {
    /// Returns the source span covered by this function declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the `func` introducer token.
    pub fn func_token(&self) -> &SyntaxToken {
        self.signature.func_token()
    }

    /// Returns the declared function name.
    pub fn name(&self) -> &SyntaxToken {
        self.signature.name()
    }

    /// Returns the generic parameter clause, if one was written.
    pub fn generic_parameters(&self) -> Option<&GenericParameterClauseSyntax> {
        self.signature.generic_parameters()
    }

    /// Returns the parameter list syntax.
    pub fn parameters(&self) -> &ParameterListSyntax {
        self.signature.parameters()
    }

    /// Returns the explicit return type clause, if one was written.
    pub fn return_type(&self) -> Option<&ReturnTypeClauseSyntax> {
        self.signature.return_type()
    }

    /// Returns the callable signature shared with interface requirements.
    pub fn signature(&self) -> &FunctionSignatureSyntax {
        &self.signature
    }

    /// Returns the trailing generic constraints, if any were written.
    pub fn where_clause(&self) -> Option<&WhereClauseSyntax> {
        self.signature.where_clause()
    }

    /// Returns the function body block.
    pub fn body(&self) -> &BlockSyntax {
        &self.body
    }
}

/// Concrete syntax for a source interface declaration.
///
/// The CST preserves the written telescope of the surface interface
/// constructor. Semantic elaboration adds the synthesized leading `This`
/// binding to form the complete internal protocol-constructor telescope; a
/// protocol proposition does not exist until a subject is also supplied. The
/// synthesized binding gives even an interface without written parameters a
/// generic context in which a `where` clause may constrain `This`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InterfaceDeclarationSyntax {
    span: Span,
    interface_token: SyntaxToken,
    name: SyntaxToken,
    generic_parameters: Option<GenericParameterClauseSyntax>,
    where_clause: Option<WhereClauseSyntax>,
    body: InterfaceBodySyntax,
}

impl InterfaceDeclarationSyntax {
    /// Returns the source span covered by the declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `interface` introducer.
    pub fn interface_token(&self) -> &SyntaxToken {
        &self.interface_token
    }

    /// Returns the declared interface name.
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the generic parameter clause, if one was written.
    pub fn generic_parameters(&self) -> Option<&GenericParameterClauseSyntax> {
        self.generic_parameters.as_ref()
    }

    /// Returns the trailing generic constraints, if any were written.
    pub fn where_clause(&self) -> Option<&WhereClauseSyntax> {
        self.where_clause.as_ref()
    }

    /// Returns the bodyless requirements in the interface body.
    pub fn body(&self) -> &InterfaceBodySyntax {
        &self.body
    }
}

/// A brace-delimited collection of interface requirements.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InterfaceBodySyntax {
    span: Span,
    left_brace: SyntaxToken,
    requirements: Vec<InterfaceRequirementSyntax>,
    right_brace: SyntaxToken,
}

impl InterfaceBodySyntax {
    /// Returns the source span covered by the block.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening brace.
    pub fn left_brace(&self) -> &SyntaxToken {
        &self.left_brace
    }

    /// Returns requirements in source order.
    pub fn requirements(&self) -> &[InterfaceRequirementSyntax] {
        &self.requirements
    }

    /// Returns the closing brace.
    pub fn right_brace(&self) -> &SyntaxToken {
        &self.right_brace
    }
}

/// One declaration-shaped requirement inside an interface.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InterfaceRequirementSyntax {
    /// A bodyless callable signature.
    Function(Box<FunctionRequirementSyntax>),
}

impl InterfaceRequirementSyntax {
    /// Returns the source span covered by the requirement.
    pub fn span(&self) -> Span {
        match self {
            Self::Function(requirement) => requirement.span(),
        }
    }
}

/// A callable interface requirement, distinct from a function definition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionRequirementSyntax {
    span: Span,
    signature: FunctionSignatureSyntax,
    terminator: DeclarationTerminatorSyntax,
}

impl FunctionRequirementSyntax {
    /// Returns the source span covered by the requirement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the required callable signature.
    pub fn signature(&self) -> &FunctionSignatureSyntax {
        &self.signature
    }

    /// Returns the explicit or line-delimited requirement terminator.
    pub fn terminator(&self) -> &DeclarationTerminatorSyntax {
        &self.terminator
    }
}

/// Concrete syntax for a plain or conformance implementation declaration.
///
/// Neither form has a written declaration name. Semantic indexing gives the
/// declaration anonymous identity; only the presence of the conformance prefix
/// makes it a candidate for automatic conformance resolution.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImplementationDeclarationSyntax {
    span: Span,
    implement_token: SyntaxToken,
    generic_parameters: Option<GenericParameterClauseSyntax>,
    conformance: Option<ConformanceImplementationPrefixSyntax>,
    implemented_type: ExpressionSyntax,
    where_clause: Option<WhereClauseSyntax>,
    body: DeclarationBlockSyntax,
}

impl ImplementationDeclarationSyntax {
    /// Returns the source span covered by the declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `implement` introducer.
    pub fn implement_token(&self) -> &SyntaxToken {
        &self.implement_token
    }

    /// Returns the implementation's generic parameter clause, if present.
    pub fn generic_parameters(&self) -> Option<&GenericParameterClauseSyntax> {
        self.generic_parameters.as_ref()
    }

    /// Returns the optional interface-and-`for` prefix.
    ///
    /// The prefix's expression is expected to await the subject written after
    /// `for`; syntax does not enforce that semantic classification.
    pub fn conformance(&self) -> Option<&ConformanceImplementationPrefixSyntax> {
        self.conformance.as_ref()
    }

    /// Returns the expression expected to denote the implemented type.
    pub fn implemented_type(&self) -> &ExpressionSyntax {
        &self.implemented_type
    }

    /// Returns the trailing generic constraints, if any were written.
    pub fn where_clause(&self) -> Option<&WhereClauseSyntax> {
        self.where_clause.as_ref()
    }

    /// Returns the complete declarations supplied by the implementation.
    pub fn body(&self) -> &DeclarationBlockSyntax {
        &self.body
    }
}

/// The grouped `InterfaceExpression for` prefix of a conformance implementation.
///
/// Semantic checking requires the expression to denote a surface interface
/// constructor or specialization that awaits the subject written after `for`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConformanceImplementationPrefixSyntax {
    span: Span,
    interface_expression: ExpressionSyntax,
    for_token: SyntaxToken,
}

impl ConformanceImplementationPrefixSyntax {
    /// Returns the source span covered by the prefix.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the expression expected to denote an interface specialization.
    pub fn interface_expression(&self) -> &ExpressionSyntax {
        &self.interface_expression
    }

    /// Returns the contextual `for` separator.
    pub fn for_token(&self) -> &SyntaxToken {
        &self.for_token
    }
}

/// A brace-delimited collection of complete declarations.
///
/// This node is intentionally different from [`BlockSyntax`]: implementation
/// bodies contain declarations, not runtime statements. The CST retains their
/// source order for fidelity, while semantic indexing treats the direct body as
/// an unordered declaration set.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclarationBlockSyntax {
    span: Span,
    left_brace: SyntaxToken,
    declarations: Vec<DeclarationSyntax>,
    right_brace: SyntaxToken,
}

impl DeclarationBlockSyntax {
    /// Returns the source span covered by the block.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening brace.
    pub fn left_brace(&self) -> &SyntaxToken {
        &self.left_brace
    }

    /// Returns declarations in source order.
    pub fn declarations(&self) -> &[DeclarationSyntax] {
        &self.declarations
    }

    /// Returns the closing brace.
    pub fn right_brace(&self) -> &SyntaxToken {
        &self.right_brace
    }
}

/// Concrete syntax for an ordered generic parameter clause.
///
/// The CST preserves an omitted annotation instead of elaborating `<T>` into
/// `<T: Type>`; semantic checking owns that language-level sugar.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericParameterClauseSyntax {
    span: Span,
    left_angle: SyntaxToken,
    parameters: Vec<GenericParameterSyntax>,
    comma_tokens: Vec<SyntaxToken>,
    right_angle: SyntaxToken,
}

impl GenericParameterClauseSyntax {
    /// Returns the source span covered by this clause.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening angle token.
    pub fn left_angle(&self) -> &SyntaxToken {
        &self.left_angle
    }

    /// Returns generic parameters in source order.
    pub fn parameters(&self) -> &[GenericParameterSyntax] {
        &self.parameters
    }

    /// Returns comma separators, including a trailing comma when present.
    pub fn comma_tokens(&self) -> &[SyntaxToken] {
        &self.comma_tokens
    }

    /// Returns the closing angle token.
    pub fn right_angle(&self) -> &SyntaxToken {
        &self.right_angle
    }
}

/// Concrete syntax for one generic compile-time binding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericParameterSyntax {
    span: Span,
    name: SyntaxToken,
    annotation: Option<ColonAnnotationSyntax>,
}

impl GenericParameterSyntax {
    /// Returns the source span covered by this parameter.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the name introduced by this parameter.
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the written annotation, before omitted `Type` sugar.
    pub fn annotation(&self) -> Option<&ColonAnnotationSyntax> {
        self.annotation.as_ref()
    }
}

/// Concrete syntax for a parameter list.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParameterListSyntax {
    span: Span,
    left_parenthesis: SyntaxToken,
    parameters: Vec<ParameterSyntax>,
    comma_tokens: Vec<SyntaxToken>,
    right_parenthesis: SyntaxToken,
}

impl ParameterListSyntax {
    /// Returns the source span covered by this parameter list.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening parenthesis.
    pub fn left_parenthesis(&self) -> &SyntaxToken {
        &self.left_parenthesis
    }

    /// Returns positional parameters in source order.
    pub fn parameters(&self) -> &[ParameterSyntax] {
        &self.parameters
    }

    /// Returns comma separators between parameters in source order.
    pub fn comma_tokens(&self) -> &[SyntaxToken] {
        &self.comma_tokens
    }

    /// Returns the closing parenthesis.
    pub fn right_parenthesis(&self) -> &SyntaxToken {
        &self.right_parenthesis
    }
}

/// Concrete syntax for a simple positional function parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParameterSyntax {
    span: Span,
    name: SyntaxToken,
    annotation: Option<ColonAnnotationSyntax>,
}

impl ParameterSyntax {
    /// Returns the source span covered by this parameter.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the internal parameter name.
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the separating colon token.
    pub fn colon(&self) -> Option<&SyntaxToken> {
        self.annotation.as_ref().map(ColonAnnotationSyntax::colon)
    }

    /// Returns the parameter's complete type annotation.
    pub fn annotation(&self) -> Option<&ColonAnnotationSyntax> {
        self.annotation.as_ref()
    }

    /// Returns the ordinary expression written as the parameter type.
    pub fn type_expression(&self) -> Option<&ExpressionSyntax> {
        self.annotation
            .as_ref()
            .map(ColonAnnotationSyntax::expression)
    }

    /// Returns whether this is the contextual, annotation-free `this` form.
    pub fn has_elided_this_annotation(&self) -> bool {
        self.name.text() == "this" && self.annotation.is_none()
    }
}

/// A trailing `where` clause containing source-order conformance constraints.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WhereClauseSyntax {
    span: Span,
    where_token: SyntaxToken,
    constraints: Vec<WhereConstraintSyntax>,
    comma_tokens: Vec<SyntaxToken>,
}

impl WhereClauseSyntax {
    /// Returns the source span covered by the complete clause.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `where` introducer.
    pub fn where_token(&self) -> &SyntaxToken {
        &self.where_token
    }

    /// Returns constraints in source order.
    pub fn constraints(&self) -> &[WhereConstraintSyntax] {
        &self.constraints
    }

    /// Returns comma separators in source order.
    pub fn comma_tokens(&self) -> &[SyntaxToken] {
        &self.comma_tokens
    }
}

/// A constraint admitted by the first `where`-clause surface.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WhereConstraintSyntax {
    /// `subject: interface-expression` requires a conformance witness.
    Conformance(WhereConformanceConstraintSyntax),
}

impl WhereConstraintSyntax {
    /// Returns the source span covered by this constraint.
    pub fn span(&self) -> Span {
        match self {
            Self::Conformance(constraint) => constraint.span(),
        }
    }
}

/// Concrete syntax for one `subject: interface-expression` constraint.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WhereConformanceConstraintSyntax {
    span: Span,
    subject: ExpressionSyntax,
    colon: SyntaxToken,
    interface_expression: ExpressionSyntax,
}

impl WhereConformanceConstraintSyntax {
    /// Returns the source span covered by this constraint.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the constrained compile-time expression.
    pub fn subject(&self) -> &ExpressionSyntax {
        &self.subject
    }

    /// Returns the separating colon token.
    pub fn colon(&self) -> &SyntaxToken {
        &self.colon
    }

    /// Returns the expression expected to denote an interface specialization.
    pub fn interface_expression(&self) -> &ExpressionSyntax {
        &self.interface_expression
    }
}

/// Concrete syntax for a `-> Type` return type clause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReturnTypeClauseSyntax {
    span: Span,
    arrow: SyntaxToken,
    type_expression: ExpressionSyntax,
}

impl ReturnTypeClauseSyntax {
    /// Returns the source span covered by this return type clause.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the `->` token.
    pub fn arrow(&self) -> &SyntaxToken {
        &self.arrow
    }

    /// Returns the ordinary expression written as the result type.
    pub fn type_expression(&self) -> &ExpressionSyntax {
        &self.type_expression
    }
}

/// Concrete syntax for a statement block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BlockSyntax {
    span: Span,
    left_brace: SyntaxToken,
    statements: Vec<StatementSyntax>,
    right_brace: SyntaxToken,
}

impl BlockSyntax {
    /// Returns the source span covered by this block.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening brace.
    pub fn left_brace(&self) -> &SyntaxToken {
        &self.left_brace
    }

    /// Returns statements in source order.
    pub fn statements(&self) -> &[StatementSyntax] {
        &self.statements
    }

    /// Returns the closing brace.
    pub fn right_brace(&self) -> &SyntaxToken {
        &self.right_brace
    }
}

/// Concrete syntax for a sequence of statements without enclosing braces.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StatementSequenceSyntax {
    span: Span,
    statements: Vec<StatementSyntax>,
}

impl StatementSequenceSyntax {
    /// Returns the source span covered by this statement sequence.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns statements in source order.
    pub fn statements(&self) -> &[StatementSyntax] {
        &self.statements
    }
}

/// Declaration-position scrap definitions parsed through their resolved reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedDeclarationScrapReference {
    reference_code_block_index: usize,
    reference: ScrapReferenceSyntax,
    definition_modules: Vec<ParsedScrapDefinitionModule>,
}

impl ParsedDeclarationScrapReference {
    /// Returns the document-local code-block index that contains the reference.
    pub fn reference_code_block_index(&self) -> usize {
        self.reference_code_block_index
    }

    /// Returns the preserved declaration-position reference syntax.
    pub fn reference(&self) -> &ScrapReferenceSyntax {
        &self.reference
    }

    /// Returns matching scrap definition bodies parsed as module chunks.
    pub fn definition_modules(&self) -> &[ParsedScrapDefinitionModule] {
        &self.definition_modules
    }
}

/// One scrap definition body parsed under module grammar.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedScrapDefinitionModule {
    code_block_index: usize,
    introduction_token_index: usize,
    raw_name: String,
    body: ModuleSyntax,
}

impl ParsedScrapDefinitionModule {
    /// Returns the document-local code-block index that contains the definition.
    pub fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the token index of the scrap definition introduction.
    pub fn introduction_token_index(&self) -> usize {
        self.introduction_token_index
    }

    /// Returns the exact scrap name text between `<<` and `>>`.
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }

    /// Returns the definition body parsed as a module chunk.
    pub fn body(&self) -> &ModuleSyntax {
        &self.body
    }
}

/// Statement-position scrap definitions parsed through their resolved reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedStatementScrapReference {
    reference_code_block_index: usize,
    reference: ScrapReferenceStatementSyntax,
    definition_bodies: Vec<ParsedScrapDefinitionBody>,
}

impl ParsedStatementScrapReference {
    /// Returns the document-local code-block index that contains the reference.
    pub fn reference_code_block_index(&self) -> usize {
        self.reference_code_block_index
    }

    /// Returns the preserved statement-position reference syntax.
    pub fn reference(&self) -> &ScrapReferenceStatementSyntax {
        &self.reference
    }

    /// Returns matching scrap definition bodies parsed as statement sequences.
    pub fn definition_bodies(&self) -> &[ParsedScrapDefinitionBody] {
        &self.definition_bodies
    }
}

/// One scrap definition body parsed under statement grammar.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedScrapDefinitionBody {
    code_block_index: usize,
    introduction_token_index: usize,
    raw_name: String,
    body: StatementSequenceSyntax,
}

impl ParsedScrapDefinitionBody {
    /// Returns the document-local code-block index that contains the definition.
    pub fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the token index of the scrap definition introduction.
    pub fn introduction_token_index(&self) -> usize {
        self.introduction_token_index
    }

    /// Returns the exact scrap name text between `<<` and `>>`.
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }

    /// Returns the definition body parsed as a statement sequence.
    pub fn body(&self) -> &StatementSequenceSyntax {
        &self.body
    }
}

/// A statement syntax node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StatementSyntax {
    /// An ordinary expression used as a statement.
    Expression(ExpressionStatementSyntax),
    /// A simple binding introduced by `let`.
    Binding(Box<BindingStatementSyntax>),
    /// A statement-position `if` / `else if` / `else` chain.
    If(Box<IfStatementSyntax>),
    /// A `return` statement.
    Return(ReturnStatementSyntax),
    /// A statement-position literate scrap reference.
    ScrapReference(ScrapReferenceStatementSyntax),
}

impl StatementSyntax {
    /// Returns the source span covered by this statement.
    pub fn span(&self) -> Span {
        match self {
            StatementSyntax::Expression(statement) => statement.span(),
            StatementSyntax::Binding(statement) => statement.span(),
            StatementSyntax::If(statement) => statement.span(),
            StatementSyntax::Return(statement) => statement.span(),
            StatementSyntax::ScrapReference(statement) => statement.span(),
        }
    }
}

/// Concrete syntax for one statement-position conditional chain.
///
/// The leading arm and every `else if` arm retain independent introducer
/// tokens, conditions, and blocks. Keeping the repeated clauses in source
/// order makes the written chain directly observable without representing it
/// as recursively nested synthetic `if` statements. A final `else` remains a
/// distinct optional clause because it has no condition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IfStatementSyntax {
    span: Span,
    if_token: SyntaxToken,
    condition: ExpressionSyntax,
    then_block: BlockSyntax,
    else_if_clauses: Vec<ElseIfClauseSyntax>,
    else_clause: Option<ElseClauseSyntax>,
}

impl IfStatementSyntax {
    /// Returns the complete source extent of this conditional chain.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the `if` token that introduces the leading arm.
    pub fn if_token(&self) -> &SyntaxToken {
        &self.if_token
    }

    /// Returns the ordinary expression that controls the leading arm.
    pub fn condition(&self) -> &ExpressionSyntax {
        &self.condition
    }

    /// Returns the block executed when the leading condition succeeds.
    pub fn then_block(&self) -> &BlockSyntax {
        &self.then_block
    }

    /// Returns written `else if` clauses in source order.
    pub fn else_if_clauses(&self) -> &[ElseIfClauseSyntax] {
        &self.else_if_clauses
    }

    /// Returns the final unconditional `else` clause, when written.
    pub fn else_clause(&self) -> Option<&ElseClauseSyntax> {
        self.else_clause.as_ref()
    }
}

/// Concrete syntax for one repeated `else if` arm.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ElseIfClauseSyntax {
    span: Span,
    else_token: SyntaxToken,
    if_token: SyntaxToken,
    condition: ExpressionSyntax,
    body: BlockSyntax,
}

impl ElseIfClauseSyntax {
    /// Returns the source extent from `else` through the arm's closing brace.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the `else` token that begins this repeated arm.
    pub fn else_token(&self) -> &SyntaxToken {
        &self.else_token
    }

    /// Returns the `if` token paired with this clause's `else`.
    pub fn if_token(&self) -> &SyntaxToken {
        &self.if_token
    }

    /// Returns the ordinary expression that controls this arm.
    pub fn condition(&self) -> &ExpressionSyntax {
        &self.condition
    }

    /// Returns the block executed when this arm's condition succeeds.
    pub fn body(&self) -> &BlockSyntax {
        &self.body
    }
}

/// Concrete syntax for the final unconditional `else` arm.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ElseClauseSyntax {
    span: Span,
    else_token: SyntaxToken,
    body: BlockSyntax,
}

impl ElseClauseSyntax {
    /// Returns the source extent from `else` through the closing brace.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the `else` token that introduces this final arm.
    pub fn else_token(&self) -> &SyntaxToken {
        &self.else_token
    }

    /// Returns the block executed after every condition fails.
    pub fn body(&self) -> &BlockSyntax {
        &self.body
    }
}

/// Concrete syntax for a literate scrap reference token.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScrapReferenceSyntax {
    token: SyntaxToken,
    raw_name: String,
}

impl ScrapReferenceSyntax {
    /// Returns the scrap reference token.
    pub fn token(&self) -> &SyntaxToken {
        &self.token
    }

    /// Returns the exact scrap name text between `<<` and `>>`.
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }

    /// Returns the source span covered by this scrap reference.
    pub fn span(&self) -> Span {
        self.token.span()
    }
}

/// Concrete syntax for an ordinary expression statement.
///
/// This node records the source-level intent to evaluate an expression as a
/// statement. It remains distinct from a wildcard discard because parsing does
/// not decide whether the checked expression's source type makes plain
/// statement use semantically admissible.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpressionStatementSyntax {
    span: Span,
    expression: ExpressionSyntax,
    terminator: StatementTerminatorSyntax,
}

impl ExpressionStatementSyntax {
    /// Returns the source span covered by this expression statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the ordinary expression evaluated by this statement.
    pub fn expression(&self) -> &ExpressionSyntax {
        &self.expression
    }

    /// Returns how the statement was terminated.
    pub fn terminator(&self) -> &StatementTerminatorSyntax {
        &self.terminator
    }
}

/// Concrete syntax for one simple binding statement.
///
/// The node preserves the binding introducer independently from its pattern so
/// that immutable and mutable bindings can share one statement shape. Only
/// `let` enters this grammar today. Semantic checking decides whether the
/// pattern introduces a name or explicitly discards the initializer.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BindingStatementSyntax {
    span: Span,
    introducer: SyntaxToken,
    pattern: SimpleBindingPatternSyntax,
    equals: SyntaxToken,
    initializer: ExpressionSyntax,
    terminator: StatementTerminatorSyntax,
}

impl BindingStatementSyntax {
    /// Returns the source span covered by this binding statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the token that introduces this binding.
    pub fn introducer(&self) -> &SyntaxToken {
        &self.introducer
    }

    /// Returns the simple pattern that receives the initializer.
    pub fn pattern(&self) -> &SimpleBindingPatternSyntax {
        &self.pattern
    }

    /// Returns the `=` token separating the pattern and initializer.
    pub fn equals(&self) -> &SyntaxToken {
        &self.equals
    }

    /// Returns the ordinary expression that initializes the binding.
    pub fn initializer(&self) -> &ExpressionSyntax {
        &self.initializer
    }

    /// Returns how the statement was terminated.
    pub fn terminator(&self) -> &StatementTerminatorSyntax {
        &self.terminator
    }
}

/// Concrete syntax for an identifier-or-wildcard binding pattern.
///
/// A **simple binding pattern** has one atomic receiver and an optional type
/// ascription over that entire receiver. Keeping the ascription outside the
/// atom preserves the common structure of `name: T` and `_: T` without
/// confusing source syntax with either form's eventual semantic meaning.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SimpleBindingPatternSyntax {
    span: Span,
    atom: SimpleBindingPatternAtomSyntax,
    type_ascription: Option<BindingPatternTypeAscriptionSyntax>,
}

impl SimpleBindingPatternSyntax {
    /// Returns the source span covered by this complete simple pattern.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the identifier or wildcard at the center of this pattern.
    pub fn atom(&self) -> &SimpleBindingPatternAtomSyntax {
        &self.atom
    }

    /// Returns the whole-pattern type ascription, when one was written.
    pub fn type_ascription(&self) -> Option<&BindingPatternTypeAscriptionSyntax> {
        self.type_ascription.as_ref()
    }
}

/// The atomic receiver of a simple binding pattern.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SimpleBindingPatternAtomSyntax {
    /// The identifier token written as this pattern atom.
    Identifier(SyntaxToken),
    /// The `_` token written as this pattern atom.
    Wildcard(SyntaxToken),
}

impl SimpleBindingPatternAtomSyntax {
    /// Returns the source token that spells this pattern atom.
    pub fn token(&self) -> &SyntaxToken {
        match self {
            SimpleBindingPatternAtomSyntax::Identifier(token)
            | SimpleBindingPatternAtomSyntax::Wildcard(token) => token,
        }
    }

    /// Returns the source span covered by this pattern atom.
    pub fn span(&self) -> Span {
        self.token().span()
    }
}

/// Concrete syntax for a whole-pattern `: type-expression` ascription.
///
/// The ascription retains its punctuation and complete type expression as one
/// source construct. It does not assert that the expression denotes a type;
/// that distinction belongs to semantic checking.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BindingPatternTypeAscriptionSyntax {
    span: Span,
    colon: SyntaxToken,
    type_expression: ExpressionSyntax,
}

impl BindingPatternTypeAscriptionSyntax {
    /// Returns the source span covered by this type ascription.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the `:` token that introduces this type ascription.
    pub fn colon(&self) -> &SyntaxToken {
        &self.colon
    }

    /// Returns the expression written as the pattern's declared type.
    pub fn type_expression(&self) -> &ExpressionSyntax {
        &self.type_expression
    }
}

/// Concrete syntax for a `return` statement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReturnStatementSyntax {
    span: Span,
    return_token: SyntaxToken,
    expression: Option<ExpressionSyntax>,
    terminator: StatementTerminatorSyntax,
}

impl ReturnStatementSyntax {
    /// Returns the source span covered by this return statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the `return` introducer token.
    pub fn return_token(&self) -> &SyntaxToken {
        &self.return_token
    }

    /// Returns the returned expression, if one was written.
    pub fn expression(&self) -> Option<&ExpressionSyntax> {
        self.expression.as_ref()
    }

    /// Returns how the statement was terminated.
    pub fn terminator(&self) -> &StatementTerminatorSyntax {
        &self.terminator
    }
}

/// Concrete syntax for a statement-position literate scrap reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScrapReferenceStatementSyntax {
    span: Span,
    reference: ScrapReferenceSyntax,
    terminator: StatementTerminatorSyntax,
}

impl ScrapReferenceStatementSyntax {
    /// Returns the source span covered by this scrap reference statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the scrap reference site.
    pub fn reference(&self) -> &ScrapReferenceSyntax {
        &self.reference
    }

    /// Returns how the statement was terminated.
    pub fn terminator(&self) -> &StatementTerminatorSyntax {
        &self.terminator
    }
}

/// Syntax that terminates a statement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StatementTerminatorSyntax {
    /// An explicit semicolon token.
    Semicolon(SyntaxToken),
    /// An implicit terminator: a line break, closing delimiter, or end of input.
    Implicit,
}

impl StatementTerminatorSyntax {
    /// Returns the explicit semicolon token, if present.
    pub fn semicolon(&self) -> Option<&SyntaxToken> {
        match self {
            StatementTerminatorSyntax::Semicolon(token) => Some(token),
            StatementTerminatorSyntax::Implicit => None,
        }
    }
}

/// An expression syntax node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExpressionSyntax {
    /// An expression enclosed in parentheses for explicit grouping.
    ///
    Parenthesized(Box<ParenthesizedExpressionSyntax>),
    /// A tuple expression, including the zero-element `()` form.
    Tuple(Box<TupleExpressionSyntax>),
    /// An empty array literal expression.
    EmptyArrayLiteral(Box<EmptyArrayLiteralExpressionSyntax>),
    /// An integer literal expression.
    IntegerLiteral(LiteralExpressionSyntax),
    /// A reserved `true` or `false` literal classified in expression context.
    BooleanLiteral(BooleanLiteralExpressionSyntax),
    /// A string literal expression.
    StringLiteral(LiteralExpressionSyntax),
    /// An identifier expression.
    Identifier(IdentifierExpressionSyntax),
    /// A function-call expression.
    Call(Box<CallExpressionSyntax>),
    /// A postfix generic application with ordinary expression arguments.
    GenericApplication(Box<GenericApplicationExpressionSyntax>),
    /// A postfix member selection.
    MemberAccess(Box<MemberAccessExpressionSyntax>),
    /// A contextual `some` prefix whose operand is a complete postfix expression.
    Some(Box<SomeExpressionSyntax>),
    /// A contextual `any` prefix whose operand is a complete postfix expression.
    Any(Box<AnyExpressionSyntax>),
    /// A contextual type ascription with language-defined precedence.
    TypeAscription(Box<TypeAscriptionExpressionSyntax>),
    /// An unresolved, flat sequence of infix operators and their operands.
    InfixOperatorSequence(Box<InfixOperatorSequenceExpressionSyntax>),
}

impl ExpressionSyntax {
    /// Returns the source span covered by this expression.
    pub fn span(&self) -> Span {
        match self {
            ExpressionSyntax::Parenthesized(expression) => expression.span(),
            ExpressionSyntax::Tuple(expression) => expression.span(),
            ExpressionSyntax::EmptyArrayLiteral(expression) => expression.span(),
            ExpressionSyntax::IntegerLiteral(expression)
            | ExpressionSyntax::StringLiteral(expression) => expression.span(),
            ExpressionSyntax::BooleanLiteral(expression) => expression.span(),
            ExpressionSyntax::Identifier(expression) => expression.span(),
            ExpressionSyntax::Call(expression) => expression.span(),
            ExpressionSyntax::GenericApplication(expression) => expression.span(),
            ExpressionSyntax::MemberAccess(expression) => expression.span(),
            ExpressionSyntax::Some(expression) => expression.span(),
            ExpressionSyntax::Any(expression) => expression.span(),
            ExpressionSyntax::TypeAscription(expression) => expression.span(),
            ExpressionSyntax::InfixOperatorSequence(expression) => expression.span(),
        }
    }

    /// Returns the first enclosed expression that is not parenthesized.
    ///
    /// Syntax clients use this operation when parentheses have completed their
    /// grouping role and the enclosed semantic category is what matters. The
    /// original node remains available to clients that need delimiter or outer
    /// span provenance.
    ///
    pub fn unparenthesized(&self) -> &ExpressionSyntax {
        let mut expression = self;
        while let ExpressionSyntax::Parenthesized(parenthesized) = expression {
            expression = parenthesized.expression();
        }
        expression
    }
}

/// Concrete syntax for one expression enclosed in grouping parentheses.
///
/// Parentheses determine which operators belong to the nested expression, but
/// they do not create a value or type constructor of their own. Keeping this
/// node distinct from [`TupleExpressionSyntax`] preserves that semantic
/// distinction while retaining both delimiters for source-faithful tools.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParenthesizedExpressionSyntax {
    span: Span,
    left_parenthesis: SyntaxToken,
    expression: ExpressionSyntax,
    right_parenthesis: SyntaxToken,
}

impl ParenthesizedExpressionSyntax {
    /// Returns the source span from the opening through the closing parenthesis.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening parenthesis.
    ///
    pub fn left_parenthesis(&self) -> &SyntaxToken {
        &self.left_parenthesis
    }

    /// Returns the independently grouped expression inside the parentheses.
    ///
    pub fn expression(&self) -> &ExpressionSyntax {
        &self.expression
    }

    /// Returns the closing parenthesis.
    ///
    pub fn right_parenthesis(&self) -> &SyntaxToken {
        &self.right_parenthesis
    }
}

/// Concrete syntax for an identifier-shaped Boolean literal word.
///
/// Lexing deliberately leaves `true` and `false` in the common identifier-word
/// category. The expression parser assigns their reserved literal meaning only
/// after the surrounding grammar has selected expression position, preserving
/// the ability of future label syntax to classify label position first.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BooleanLiteralExpressionSyntax {
    token: SyntaxToken,
    value: bool,
}

impl BooleanLiteralExpressionSyntax {
    /// Returns the identifier-shaped source token spelling this literal.
    pub fn token(&self) -> &SyntaxToken {
        &self.token
    }

    /// Returns the Boolean value selected by the exact source spelling.
    pub fn value(&self) -> bool {
        self.value
    }

    /// Returns the exact source extent of the literal word.
    pub fn span(&self) -> Span {
        self.token.span()
    }
}

/// Concrete syntax for a parenthesized tuple expression.
///
/// Tuple delimiters, elements, and separating commas have independent source
/// provenance. The current parser constructs only the zero-element case, while
/// the representation admits later non-empty tuple parsing without replacing
/// the Unit syntax node or reconstructing punctuation.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TupleExpressionSyntax {
    span: Span,
    left_parenthesis: SyntaxToken,
    elements: Vec<ExpressionSyntax>,
    comma_tokens: Vec<SyntaxToken>,
    right_parenthesis: SyntaxToken,
}

impl TupleExpressionSyntax {
    /// Returns the source span from the opening through the closing parenthesis.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening parenthesis.
    pub fn left_parenthesis(&self) -> &SyntaxToken {
        &self.left_parenthesis
    }

    /// Returns tuple elements in source order.
    pub fn elements(&self) -> &[ExpressionSyntax] {
        &self.elements
    }

    /// Returns comma separators in source order.
    pub fn comma_tokens(&self) -> &[SyntaxToken] {
        &self.comma_tokens
    }

    /// Returns the closing parenthesis.
    pub fn right_parenthesis(&self) -> &SyntaxToken {
        &self.right_parenthesis
    }
}

/// Concrete syntax for the contextual `some InterfaceExpression` prefix.
///
/// The parser records the prefix only when `some` is followed by an operand;
/// a lone `some` remains an ordinary identifier. Semantic checking determines
/// whether the operand denotes an interface constructor or specialization that
/// can receive the opaque type as its subject.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SomeExpressionSyntax {
    span: Span,
    some_token: SyntaxToken,
    operand: ExpressionSyntax,
}

impl SomeExpressionSyntax {
    /// Returns the source span covered by the prefix and its operand.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `some` introducer.
    pub fn some_token(&self) -> &SyntaxToken {
        &self.some_token
    }

    /// Returns the complete postfix operand owned by the prefix.
    pub fn operand(&self) -> &ExpressionSyntax {
        &self.operand
    }
}

/// Concrete syntax for the contextual `any InterfaceExpression` prefix.
///
/// Like [`SomeExpressionSyntax`], this node preserves language syntax without
/// claiming that the prototype can yet elaborate existential interface values.
/// A lone `any` remains an ordinary identifier.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AnyExpressionSyntax {
    span: Span,
    any_token: SyntaxToken,
    operand: ExpressionSyntax,
}

impl AnyExpressionSyntax {
    /// Returns the source span covered by the prefix and its operand.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `any` introducer.
    pub fn any_token(&self) -> &SyntaxToken {
        &self.any_token
    }

    /// Returns the complete postfix operand owned by the prefix.
    pub fn operand(&self) -> &ExpressionSyntax {
        &self.operand
    }
}

/// Concrete syntax for the contextual type ascription `operand as Type`.
///
/// Symbolic operators remain a flat, unresolved sequence because their
/// declarations determine precedence.  The language instead fixes `as` below
/// that sequence and makes it non-associative, so this dedicated node owns one
/// complete infix operand and one postfix destination expression.  Semantic
/// checking, rather than parsing, decides whether the destination denotes a
/// type and whether the operand can be converted to it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypeAscriptionExpressionSyntax {
    span: Span,
    operand: ExpressionSyntax,
    as_token: SyntaxToken,
    type_expression: ExpressionSyntax,
}

impl TypeAscriptionExpressionSyntax {
    /// Returns the source span from the operand through the destination type.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the complete unresolved-infix expression being ascribed.
    pub fn operand(&self) -> &ExpressionSyntax {
        &self.operand
    }

    /// Returns the contextual `as` token.
    pub fn as_token(&self) -> &SyntaxToken {
        &self.as_token
    }

    /// Returns the postfix expression written as the destination type.
    pub fn type_expression(&self) -> &ExpressionSyntax {
        &self.type_expression
    }
}

/// Concrete syntax for the empty array literal `[]`.
///
/// The two delimiter tokens remain distinct so diagnostics and source tools
/// retain their exact spelling and spans. Non-empty arrays and dictionaries do
/// not yet have CST representations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmptyArrayLiteralExpressionSyntax {
    span: Span,
    left_bracket: SyntaxToken,
    right_bracket: SyntaxToken,
}

impl EmptyArrayLiteralExpressionSyntax {
    /// Returns the source span from the opening through the closing bracket.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening `[` token.
    pub fn left_bracket(&self) -> &SyntaxToken {
        &self.left_bracket
    }

    /// Returns the closing `]` token.
    pub fn right_bracket(&self) -> &SyntaxToken {
        &self.right_bracket
    }
}

/// Concrete syntax for a sequence of unresolved infix operations.
///
/// Operator declarations, rather than a parser-owned precedence table,
/// determine how Lace operators associate.  The syntax tree therefore keeps
/// every source operand and operator in one flat sequence for semantic
/// resolution.  The parser guarantees that a sequence has at least two
/// operands and that `operators().len() + 1 == operands().len()`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InfixOperatorSequenceExpressionSyntax {
    span: Span,
    operands: Vec<ExpressionSyntax>,
    operators: Vec<SyntaxToken>,
}

impl InfixOperatorSequenceExpressionSyntax {
    /// Returns the source span from the first operand through the last.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns postfix operands in source order.
    pub fn operands(&self) -> &[ExpressionSyntax] {
        &self.operands
    }

    /// Returns the exact unresolved operator tokens in source order.
    pub fn operators(&self) -> &[SyntaxToken] {
        &self.operators
    }
}

/// Concrete syntax for applying compile-time arguments to a generic value.
///
/// Neither the base nor the arguments are classified syntactically as types.
/// Semantic checking determines whether they are valid compile-time terms in
/// the context established by the generic declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericApplicationExpressionSyntax {
    span: Span,
    base: ExpressionSyntax,
    left_angle: SyntaxToken,
    arguments: Vec<ExpressionSyntax>,
    comma_tokens: Vec<SyntaxToken>,
    right_angle: SyntaxToken,
}

impl GenericApplicationExpressionSyntax {
    /// Returns the source span covered by this application.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the ordinary expression being specialized.
    pub fn base(&self) -> &ExpressionSyntax {
        &self.base
    }

    /// Returns the opening angle token.
    pub fn left_angle(&self) -> &SyntaxToken {
        &self.left_angle
    }

    /// Returns compile-time argument expressions in source order.
    pub fn arguments(&self) -> &[ExpressionSyntax] {
        &self.arguments
    }

    /// Returns comma separators, including a trailing comma when present.
    pub fn comma_tokens(&self) -> &[SyntaxToken] {
        &self.comma_tokens
    }

    /// Returns the closing angle token.
    pub fn right_angle(&self) -> &SyntaxToken {
        &self.right_angle
    }
}

/// Concrete syntax for selecting a named or positional member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MemberAccessExpressionSyntax {
    span: Span,
    base: ExpressionSyntax,
    dot: SyntaxToken,
    member: SyntaxToken,
}

impl MemberAccessExpressionSyntax {
    /// Returns the source span covered by this member access.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the expression from which the member is selected.
    pub fn base(&self) -> &ExpressionSyntax {
        &self.base
    }

    /// Returns the separating dot token.
    pub fn dot(&self) -> &SyntaxToken {
        &self.dot
    }

    /// Returns the identifier or positional integer member token.
    pub fn member(&self) -> &SyntaxToken {
        &self.member
    }
}

/// Concrete syntax for a literal expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LiteralExpressionSyntax {
    token: SyntaxToken,
}

impl LiteralExpressionSyntax {
    /// Returns the literal token.
    pub fn token(&self) -> &SyntaxToken {
        &self.token
    }

    /// Returns the source span covered by this literal expression.
    pub fn span(&self) -> Span {
        self.token.span()
    }
}

/// Concrete syntax for an identifier expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IdentifierExpressionSyntax {
    name: SyntaxToken,
}

impl IdentifierExpressionSyntax {
    /// Returns the identifier token.
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the source span covered by this identifier expression.
    pub fn span(&self) -> Span {
        self.name.span()
    }
}

/// Concrete syntax for a function-call expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallExpressionSyntax {
    span: Span,
    callee: ExpressionSyntax,
    left_parenthesis: SyntaxToken,
    arguments: Vec<ExpressionSyntax>,
    comma_tokens: Vec<SyntaxToken>,
    right_parenthesis: SyntaxToken,
}

impl CallExpressionSyntax {
    /// Returns the source span covered by this call expression.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the expression being called.
    pub fn callee(&self) -> &ExpressionSyntax {
        &self.callee
    }

    /// Returns the opening parenthesis.
    pub fn left_parenthesis(&self) -> &SyntaxToken {
        &self.left_parenthesis
    }

    /// Returns call arguments in source order.
    pub fn arguments(&self) -> &[ExpressionSyntax] {
        &self.arguments
    }

    /// Returns comma separators between arguments in source order.
    pub fn comma_tokens(&self) -> &[SyntaxToken] {
        &self.comma_tokens
    }

    /// Returns the closing parenthesis.
    pub fn right_parenthesis(&self) -> &SyntaxToken {
        &self.right_parenthesis
    }
}

/// Error returned when a token stream cannot be parsed as the requested syntax.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParseError {
    diagnostic: Box<Diagnostic>,
}

impl ParseError {
    /// Returns the structured parse diagnostic.
    pub fn diagnostic(&self) -> &Diagnostic {
        &self.diagnostic
    }

    /// Returns the structured parse diagnostics as a borrowed singleton slice.
    ///
    /// Parsing stops at the first error. The slice-shaped view lets compiler
    /// clients consume that error through the same interface as phases that can
    /// report multiple diagnostics without allocating or cloning it.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        std::slice::from_ref(self.diagnostic.as_ref())
    }

    fn with_secondary_label(self, label: Label) -> Self {
        let diagnostic = *self.diagnostic;

        Self {
            diagnostic: Box::new(diagnostic.with_secondary_label(label)),
        }
    }

    fn with_note(self, note: impl Into<String>) -> Self {
        let diagnostic = *self.diagnostic;

        Self {
            diagnostic: Box::new(diagnostic.with_note(note)),
        }
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.diagnostic.message())
    }
}

impl Error for ParseError {}

/// Parses a module-level token range from one lexed code block.
pub fn parse_module_chunk(
    lexed_code_block: &LexedCodeBlock,
    range: TokenRange,
) -> Result<ModuleSyntax, ParseError> {
    if range.end() > lexed_code_block.tokens().len() {
        return Err(range_out_of_bounds_error(lexed_code_block, range));
    }

    Parser::new(lexed_code_block, range).parse_module()
}

/// Parses a statement-sequence token range from one lexed code block.
pub fn parse_statement_sequence(
    lexed_code_block: &LexedCodeBlock,
    range: TokenRange,
) -> Result<StatementSequenceSyntax, ParseError> {
    if range.end() > lexed_code_block.tokens().len() {
        return Err(range_out_of_bounds_error(lexed_code_block, range));
    }

    Parser::new(lexed_code_block, range).parse_statement_sequence()
}

/// Parses definition bodies resolved for one declaration-position scrap reference.
///
/// The code-block indexes are local to the document represented by `graph` and
/// `lexed_code_blocks`. The returned syntax is associated with the preserved
/// reference node; it does not replace the reference with expanded tokens.
pub fn parse_resolved_declaration_scrap_reference(
    lexed_code_blocks: &[LexedCodeBlock],
    graph: &ResolvedScrapGraph,
    reference_code_block_index: usize,
    reference: &ScrapReferenceSyntax,
) -> Result<ParsedDeclarationScrapReference, ParseError> {
    let resolved_reference = graph
        .references()
        .iter()
        .find(|resolved_reference| {
            resolved_reference.reference().code_block_index() == reference_code_block_index
                && resolved_reference.reference().token_index() == reference.token().token_index()
        })
        .ok_or_else(|| {
            resolved_declaration_scrap_reference_not_found_error(
                reference_code_block_index,
                reference,
            )
        })?;
    let mut definition_modules = Vec::with_capacity(resolved_reference.definitions().len());

    for definition in resolved_reference.definitions() {
        let lexed_code_block = lexed_code_blocks
            .get(definition.code_block_index())
            .ok_or_else(|| {
                resolved_scrap_definition_code_block_out_of_bounds_error(
                    definition.code_block_index(),
                    lexed_code_blocks.len(),
                    definition.span(),
                )
            })?;
        let body = parse_module_chunk(lexed_code_block, definition.body()).map_err(|source| {
            source
                .with_secondary_label(Label::new(
                    reference.span(),
                    format!(
                        "scrap reference `{}` is parsed as declarations here",
                        reference.raw_name()
                    ),
                ))
                .with_note(format!(
                    "while parsing definition of declaration scrap `{}`",
                    definition.raw_name()
                ))
        })?;

        definition_modules.push(ParsedScrapDefinitionModule {
            code_block_index: definition.code_block_index(),
            introduction_token_index: definition.introduction_token_index(),
            raw_name: definition.raw_name().to_owned(),
            body,
        });
    }

    Ok(ParsedDeclarationScrapReference {
        reference_code_block_index,
        reference: reference.clone(),
        definition_modules,
    })
}

/// Parses definition bodies resolved for one statement-position scrap reference.
///
/// The code-block indexes are local to the document represented by `graph` and
/// `lexed_code_blocks`. The returned syntax is associated with the preserved
/// reference node; it does not replace the reference with expanded tokens.
pub fn parse_resolved_statement_scrap_reference(
    lexed_code_blocks: &[LexedCodeBlock],
    graph: &ResolvedScrapGraph,
    reference_code_block_index: usize,
    reference: &ScrapReferenceStatementSyntax,
) -> Result<ParsedStatementScrapReference, ParseError> {
    let reference_token_index = reference.reference().token().token_index();
    let resolved_reference = graph
        .references()
        .iter()
        .find(|resolved_reference| {
            resolved_reference.reference().code_block_index() == reference_code_block_index
                && resolved_reference.reference().token_index() == reference_token_index
        })
        .ok_or_else(|| {
            resolved_statement_scrap_reference_not_found_error(
                reference_code_block_index,
                reference,
            )
        })?;
    let mut definition_bodies = Vec::with_capacity(resolved_reference.definitions().len());

    for definition in resolved_reference.definitions() {
        let lexed_code_block = lexed_code_blocks
            .get(definition.code_block_index())
            .ok_or_else(|| {
                resolved_scrap_definition_code_block_out_of_bounds_error(
                    definition.code_block_index(),
                    lexed_code_blocks.len(),
                    definition.span(),
                )
            })?;
        let body =
            parse_statement_sequence(lexed_code_block, definition.body()).map_err(|source| {
                source
                    .with_secondary_label(Label::new(
                        reference.reference().span(),
                        format!(
                            "scrap reference `{}` is parsed as statements here",
                            reference.reference().raw_name()
                        ),
                    ))
                    .with_note(format!(
                        "while parsing definition of statement scrap `{}`",
                        definition.raw_name()
                    ))
            })?;

        definition_bodies.push(ParsedScrapDefinitionBody {
            code_block_index: definition.code_block_index(),
            introduction_token_index: definition.introduction_token_index(),
            raw_name: definition.raw_name().to_owned(),
            body,
        });
    }

    Ok(ParsedStatementScrapReference {
        reference_code_block_index,
        reference: reference.clone(),
        definition_bodies,
    })
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum SyntaxCategory {
    Declaration,
    Statement,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SyntaxConstruct {
    AliasDeclaration,
    BindingStatement,
    FunctionDeclaration,
    IfStatement,
    InterfaceDeclaration,
    ImplementationDeclaration,
    ReturnStatement,
}

/// A context-sensitive token that delimits an expression without belonging to
/// the ordinary expression grammar.
///
/// A closing generic angle is lexed as an operator, so an expression parser
/// that merely collects operator tokens would otherwise absorb `>` (or the
/// leading angle of `>>`) as an infix operation.  Keeping this boundary as an
/// explicit parser input confines that exception to angle-delimited lists;
/// ordinary expressions remain free to use `>` as an operator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ExpressionBoundary {
    Ordinary,
    ClosingAngle,
}

impl SyntaxConstruct {
    fn category(self) -> SyntaxCategory {
        match self {
            SyntaxConstruct::AliasDeclaration
            | SyntaxConstruct::FunctionDeclaration
            | SyntaxConstruct::InterfaceDeclaration
            | SyntaxConstruct::ImplementationDeclaration => SyntaxCategory::Declaration,
            SyntaxConstruct::BindingStatement
            | SyntaxConstruct::IfStatement
            | SyntaxConstruct::ReturnStatement => SyntaxCategory::Statement,
        }
    }
}

#[derive(Debug)]
struct SyntaxRegistry {
    by_introducer: HashMap<&'static str, Vec<SyntaxConstruct>>,
}

impl SyntaxRegistry {
    fn standard() -> Self {
        let mut registry = Self {
            by_introducer: HashMap::new(),
        };

        registry.register("alias", SyntaxConstruct::AliasDeclaration);
        registry.register("func", SyntaxConstruct::FunctionDeclaration);
        registry.register("interface", SyntaxConstruct::InterfaceDeclaration);
        registry.register("implement", SyntaxConstruct::ImplementationDeclaration);
        registry.register("if", SyntaxConstruct::IfStatement);
        registry.register("let", SyntaxConstruct::BindingStatement);
        registry.register("return", SyntaxConstruct::ReturnStatement);

        registry
    }

    fn register(&mut self, introducer: &'static str, construct: SyntaxConstruct) {
        self.by_introducer
            .entry(introducer)
            .or_default()
            .push(construct);
    }

    fn construct_for(&self, introducer: &str, category: SyntaxCategory) -> Option<SyntaxConstruct> {
        self.by_introducer
            .get(introducer)?
            .iter()
            .copied()
            .find(|construct| construct.category() == category)
    }
}

#[derive(Debug)]
struct Parser<'code> {
    lexed_code_block: &'code LexedCodeBlock,
    range: TokenRange,
    cursor: usize,
    /// The unconsumed suffix of a contextually split operator token.
    ///
    /// The lexical cursor already points past the suffix's containing token.
    /// Treating this fragment as the current token preserves a single forward
    /// cursor while allowing nested parsers to consume adjacent angle brackets
    /// one at a time.
    pending_token_fragment: Option<SyntaxToken>,
    registry: SyntaxRegistry,
    context_stack: Vec<&'static str>,
}

impl<'code> Parser<'code> {
    fn new(lexed_code_block: &'code LexedCodeBlock, range: TokenRange) -> Self {
        Self {
            lexed_code_block,
            cursor: range.start(),
            range,
            pending_token_fragment: None,
            registry: SyntaxRegistry::standard(),
            context_stack: Vec::new(),
        }
    }

    fn parse_module(mut self) -> Result<ModuleSyntax, ParseError> {
        self.context_stack.push("while parsing a module chunk");

        let mut declarations = Vec::new();

        while !self.is_at_end() {
            declarations.push(self.parse_declaration()?);
        }

        self.context_stack.pop();

        Ok(ModuleSyntax {
            span: range_span(self.lexed_code_block, self.range),
            declarations,
        })
    }

    fn parse_statement_sequence(mut self) -> Result<StatementSequenceSyntax, ParseError> {
        self.context_stack
            .push("while parsing a statement sequence");

        let mut statements = Vec::new();

        while !self.is_at_end() {
            statements.push(self.parse_statement()?);
        }

        self.context_stack.pop();

        Ok(StatementSequenceSyntax {
            span: range_span(self.lexed_code_block, self.range),
            statements,
        })
    }

    fn parse_declaration(&mut self) -> Result<DeclarationSyntax, ParseError> {
        if self.current_token_kind() == Some(&TokenKind::ScrapReference) {
            return self
                .parse_scrap_reference()
                .map(DeclarationSyntax::ScrapReference);
        }

        let Some(construct) = self.construct_for_lookahead(SyntaxCategory::Declaration) else {
            return Err(self.error_at_current(
                "expected a declaration",
                "this token cannot start a declaration",
            ));
        };

        match construct {
            SyntaxConstruct::AliasDeclaration => self
                .parse_alias_declaration()
                .map(Box::new)
                .map(DeclarationSyntax::Alias),
            SyntaxConstruct::FunctionDeclaration => self
                .parse_function_declaration()
                .map(Box::new)
                .map(DeclarationSyntax::Function),
            SyntaxConstruct::InterfaceDeclaration => self
                .parse_interface_declaration()
                .map(Box::new)
                .map(DeclarationSyntax::Interface),
            SyntaxConstruct::ImplementationDeclaration => self
                .parse_implementation_declaration()
                .map(Box::new)
                .map(DeclarationSyntax::Implementation),
            SyntaxConstruct::BindingStatement
            | SyntaxConstruct::IfStatement
            | SyntaxConstruct::ReturnStatement => {
                unreachable!("statements are not declarations")
            }
        }
    }

    fn parse_alias_declaration(&mut self) -> Result<AliasDeclarationSyntax, ParseError> {
        self.context_stack
            .push("while parsing an alias declaration");

        let result = (|| {
            let alias_token = self.expect_token_kind(TokenKind::Identifier, "`alias`")?;
            let name = self.expect_user_defined_name("alias name")?;
            let annotation = if self.current_token_kind() == Some(&TokenKind::Colon) {
                let colon = self.consume_current_token()?;
                let type_expression = self.parse_expression()?;
                let span = span_between(colon.span(), type_expression.span());

                Some(ColonAnnotationSyntax {
                    span,
                    colon,
                    expression: type_expression,
                })
            } else {
                None
            };
            let equals = self.expect_token_kind(TokenKind::Equals, "`=` after alias name")?;
            let value = self.parse_expression()?;
            let terminator = self.parse_declaration_terminator()?;
            let end_span = match &terminator {
                DeclarationTerminatorSyntax::Semicolon(semicolon) => semicolon.span(),
                DeclarationTerminatorSyntax::Implicit => value.span(),
            };
            let span = span_between(alias_token.span(), end_span);

            Ok(AliasDeclarationSyntax {
                span,
                alias_token,
                name,
                annotation,
                equals,
                value,
                terminator,
            })
        })();

        self.context_stack.pop();

        result
    }

    fn parse_function_declaration(&mut self) -> Result<FunctionDeclarationSyntax, ParseError> {
        self.context_stack
            .push("while parsing a function declaration");

        let result = (|| {
            let signature = self.parse_function_signature()?;
            let body = self.parse_block()?;
            let span = span_between(signature.span(), body.span());

            Ok(FunctionDeclarationSyntax {
                span,
                signature,
                body,
            })
        })();

        self.context_stack.pop();

        result
    }

    fn parse_function_signature(&mut self) -> Result<FunctionSignatureSyntax, ParseError> {
        let func_token = self.expect_token_kind(TokenKind::Identifier, "`func`")?;
        let name = self.expect_user_defined_name("function name")?;
        let generic_parameters = if self.current_token_starts_with_opening_angle() {
            Some(self.parse_generic_parameter_clause()?)
        } else {
            None
        };
        let parameters = self.parse_parameter_list()?;
        let return_type = if self.current_token_kind() == Some(&TokenKind::Arrow) {
            Some(self.parse_return_type_clause()?)
        } else {
            None
        };
        let where_clause = self.parse_optional_where_clause(generic_parameters.is_some())?;
        let end_span = where_clause.as_ref().map_or_else(
            || {
                return_type
                    .as_ref()
                    .map_or_else(|| parameters.span(), ReturnTypeClauseSyntax::span)
            },
            WhereClauseSyntax::span,
        );
        let span = span_between(func_token.span(), end_span);

        Ok(FunctionSignatureSyntax {
            span,
            func_token,
            name,
            generic_parameters,
            parameters,
            return_type,
            where_clause,
        })
    }

    fn parse_interface_declaration(&mut self) -> Result<InterfaceDeclarationSyntax, ParseError> {
        self.context_stack
            .push("while parsing an interface declaration");

        let result = (|| {
            let interface_token = self.expect_contextual_identifier("interface", "`interface`")?;
            let name = self.expect_user_defined_name("interface name")?;
            let generic_parameters = if self.current_token_starts_with_opening_angle() {
                Some(self.parse_generic_parameter_clause()?)
            } else {
                None
            };
            // Every interface has the synthesized leading `This` parameter, so
            // even a declaration with no written parameters has a binder that
            // its `where` clause may constrain.
            let where_clause = self.parse_optional_where_clause(true)?;
            let body = self.parse_interface_requirement_block()?;
            let span = span_between(interface_token.span(), body.span());

            Ok(InterfaceDeclarationSyntax {
                span,
                interface_token,
                name,
                generic_parameters,
                where_clause,
                body,
            })
        })();

        self.context_stack.pop();
        result
    }

    fn parse_interface_requirement_block(&mut self) -> Result<InterfaceBodySyntax, ParseError> {
        let left_brace = self.expect_token_kind(TokenKind::LeftBrace, "`{`")?;
        let mut requirements = Vec::new();

        while !self.is_at_end() && self.current_token_kind() != Some(&TokenKind::RightBrace) {
            if self.current_token_kind() != Some(&TokenKind::Identifier)
                || self.current_token_text() != Some("func")
            {
                return Err(self.error_at_current(
                    "expected an interface requirement",
                    "the current interface surface admits only bodyless `func` requirements",
                ));
            }

            let signature = self.parse_function_signature()?;
            let terminator = self.parse_interface_requirement_terminator()?;
            let end_span = match &terminator {
                DeclarationTerminatorSyntax::Semicolon(semicolon) => semicolon.span(),
                DeclarationTerminatorSyntax::Implicit => signature.span(),
            };
            let span = span_between(signature.span(), end_span);
            requirements.push(InterfaceRequirementSyntax::Function(Box::new(
                FunctionRequirementSyntax {
                    span,
                    signature,
                    terminator,
                },
            )));
        }

        let right_brace = self.expect_token_kind(TokenKind::RightBrace, "`}`")?;
        let span = span_between(left_brace.span(), right_brace.span());

        Ok(InterfaceBodySyntax {
            span,
            left_brace,
            requirements,
            right_brace,
        })
    }

    fn parse_implementation_declaration(
        &mut self,
    ) -> Result<ImplementationDeclarationSyntax, ParseError> {
        self.context_stack
            .push("while parsing an implementation declaration");

        let result = (|| {
            let implement_token = self.expect_contextual_identifier("implement", "`implement`")?;
            let generic_parameters = if self.current_token_starts_with_opening_angle() {
                Some(self.parse_generic_parameter_clause()?)
            } else {
                None
            };
            let first_expression = self.parse_expression()?;
            let (conformance, implemented_type) =
                if self.current_token_is_contextual_identifier("for") {
                    let for_token = self.expect_contextual_identifier("for", "`for`")?;
                    let prefix_span = span_between(first_expression.span(), for_token.span());
                    let implemented_type = self.parse_expression()?;
                    (
                        Some(ConformanceImplementationPrefixSyntax {
                            span: prefix_span,
                            interface_expression: first_expression,
                            for_token,
                        }),
                        implemented_type,
                    )
                } else {
                    (None, first_expression)
                };
            let where_clause = self.parse_optional_where_clause(generic_parameters.is_some())?;
            let body = self.parse_declaration_block()?;
            let span = span_between(implement_token.span(), body.span());

            Ok(ImplementationDeclarationSyntax {
                span,
                implement_token,
                generic_parameters,
                conformance,
                implemented_type,
                where_clause,
                body,
            })
        })();

        self.context_stack.pop();
        result
    }

    fn parse_declaration_block(&mut self) -> Result<DeclarationBlockSyntax, ParseError> {
        let left_brace = self.expect_token_kind(TokenKind::LeftBrace, "`{`")?;
        let mut declarations = Vec::new();

        while !self.is_at_end() && self.current_token_kind() != Some(&TokenKind::RightBrace) {
            declarations.push(self.parse_declaration()?);
        }

        let right_brace = self.expect_token_kind(TokenKind::RightBrace, "`}`")?;
        let span = span_between(left_brace.span(), right_brace.span());

        Ok(DeclarationBlockSyntax {
            span,
            left_brace,
            declarations,
            right_brace,
        })
    }

    fn parse_optional_where_clause(
        &mut self,
        has_constraint_scope: bool,
    ) -> Result<Option<WhereClauseSyntax>, ParseError> {
        if !self.current_token_is_contextual_identifier("where") {
            return Ok(None);
        }
        if !has_constraint_scope {
            return Err(self.error_at_current(
                "expected a generic parameter clause before `where`",
                "a `where` clause constrains parameters introduced by the declaration",
            ));
        }

        self.parse_where_clause().map(Some)
    }

    fn parse_where_clause(&mut self) -> Result<WhereClauseSyntax, ParseError> {
        let where_token = self.expect_contextual_identifier("where", "`where`")?;
        let mut constraints = Vec::new();
        let mut comma_tokens = Vec::new();

        loop {
            let subject = self.parse_expression()?;
            let colon =
                self.expect_token_kind(TokenKind::Colon, "`:` in conformance constraint")?;
            let interface_expression = self.parse_expression()?;
            let span = span_between(subject.span(), interface_expression.span());
            constraints.push(WhereConstraintSyntax::Conformance(
                WhereConformanceConstraintSyntax {
                    span,
                    subject,
                    colon,
                    interface_expression,
                },
            ));

            if self.current_token_kind() != Some(&TokenKind::Comma) {
                break;
            }
            comma_tokens.push(self.consume_current_token()?);
        }

        let end_span = constraints
            .last()
            .expect("a parsed where clause contains at least one constraint")
            .span();
        let span = span_between(where_token.span(), end_span);

        Ok(WhereClauseSyntax {
            span,
            where_token,
            constraints,
            comma_tokens,
        })
    }

    fn parse_generic_parameter_clause(
        &mut self,
    ) -> Result<GenericParameterClauseSyntax, ParseError> {
        let left_angle = self.consume_opening_angle("opening generic parameter angle")?;
        if self.current_token_starts_with_closing_angle() {
            return Err(self.error_at_current(
                "expected a generic parameter",
                "a generic parameter clause cannot be empty",
            ));
        }

        let mut parameters = Vec::new();
        let mut comma_tokens = Vec::new();
        loop {
            parameters.push(self.parse_generic_parameter()?);

            if self.current_token_kind() != Some(&TokenKind::Comma) {
                break;
            }

            comma_tokens.push(self.consume_current_token()?);
            if self.current_token_starts_with_closing_angle() {
                break;
            }
        }

        let right_angle = self.consume_closing_angle("closing generic parameter angle")?;
        let span = span_between(left_angle.span(), right_angle.span());

        Ok(GenericParameterClauseSyntax {
            span,
            left_angle,
            parameters,
            comma_tokens,
            right_angle,
        })
    }

    fn parse_generic_parameter(&mut self) -> Result<GenericParameterSyntax, ParseError> {
        let name = self.expect_user_defined_name("generic parameter name")?;
        let annotation = if self.current_token_kind() == Some(&TokenKind::Colon) {
            let colon = self.consume_current_token()?;
            let type_expression = self.parse_expression_before_closing_angle()?;
            let span = span_between(colon.span(), type_expression.span());

            Some(ColonAnnotationSyntax {
                span,
                colon,
                expression: type_expression,
            })
        } else {
            None
        };
        let end_span = annotation
            .as_ref()
            .map_or_else(|| name.span(), ColonAnnotationSyntax::span);
        let span = span_between(name.span(), end_span);

        Ok(GenericParameterSyntax {
            span,
            name,
            annotation,
        })
    }

    fn parse_parameter_list(&mut self) -> Result<ParameterListSyntax, ParseError> {
        let left_parenthesis =
            self.expect_token_kind(TokenKind::LeftParenthesis, "opening parameter parenthesis")?;
        let mut parameters = Vec::new();
        let mut comma_tokens = Vec::new();

        if self.current_token_kind() != Some(&TokenKind::RightParenthesis) {
            loop {
                parameters.push(self.parse_parameter()?);

                if self.current_token_kind() != Some(&TokenKind::Comma) {
                    break;
                }

                comma_tokens.push(self.expect_token_kind(TokenKind::Comma, "parameter comma")?);
            }
        }

        let right_parenthesis =
            self.expect_token_kind(TokenKind::RightParenthesis, "closing parameter parenthesis")?;
        let span = span_between(left_parenthesis.span(), right_parenthesis.span());

        Ok(ParameterListSyntax {
            span,
            left_parenthesis,
            parameters,
            comma_tokens,
            right_parenthesis,
        })
    }

    fn parse_parameter(&mut self) -> Result<ParameterSyntax, ParseError> {
        let name = self.expect_user_defined_name("parameter name")?;
        let annotation = if self.current_token_kind() == Some(&TokenKind::Colon) {
            let colon = self.consume_current_token()?;
            let type_expression = self.parse_expression()?;
            let span = span_between(colon.span(), type_expression.span());
            Some(ColonAnnotationSyntax {
                span,
                colon,
                expression: type_expression,
            })
        } else if name.text() == "this" {
            None
        } else {
            return Err(self.error_at_current(
                "expected `:` after parameter name",
                "only the contextual `this` parameter may omit its annotation",
            ));
        };
        let end_span = annotation
            .as_ref()
            .map_or_else(|| name.span(), ColonAnnotationSyntax::span);
        let span = span_between(name.span(), end_span);

        Ok(ParameterSyntax {
            span,
            name,
            annotation,
        })
    }

    fn parse_return_type_clause(&mut self) -> Result<ReturnTypeClauseSyntax, ParseError> {
        let arrow = self.expect_token_kind(TokenKind::Arrow, "`->`")?;
        let type_expression = self.parse_expression()?;
        let span = span_between(arrow.span(), type_expression.span());

        Ok(ReturnTypeClauseSyntax {
            span,
            arrow,
            type_expression,
        })
    }

    fn parse_block(&mut self) -> Result<BlockSyntax, ParseError> {
        self.context_stack.push("while parsing a statement block");

        let result = (|| {
            let left_brace = self.expect_token_kind(TokenKind::LeftBrace, "`{`")?;
            let mut statements = Vec::new();

            while !self.is_at_end() && self.current_token_kind() != Some(&TokenKind::RightBrace) {
                statements.push(self.parse_statement()?);
            }

            let right_brace = self.expect_token_kind(TokenKind::RightBrace, "`}`")?;
            let span = span_between(left_brace.span(), right_brace.span());

            Ok(BlockSyntax {
                span,
                left_brace,
                statements,
                right_brace,
            })
        })();

        self.context_stack.pop();

        result
    }

    fn parse_statement(&mut self) -> Result<StatementSyntax, ParseError> {
        if self.current_token_kind() == Some(&TokenKind::ScrapReference) {
            return self
                .parse_scrap_reference_statement()
                .map(StatementSyntax::ScrapReference);
        }

        if let Some(construct) = self.construct_for_lookahead(SyntaxCategory::Statement) {
            return match construct {
                SyntaxConstruct::BindingStatement => self
                    .parse_binding_statement()
                    .map(Box::new)
                    .map(StatementSyntax::Binding),
                SyntaxConstruct::IfStatement => self
                    .parse_if_statement()
                    .map(Box::new)
                    .map(StatementSyntax::If),
                SyntaxConstruct::ReturnStatement => {
                    self.parse_return_statement().map(StatementSyntax::Return)
                }
                SyntaxConstruct::AliasDeclaration
                | SyntaxConstruct::FunctionDeclaration
                | SyntaxConstruct::InterfaceDeclaration
                | SyntaxConstruct::ImplementationDeclaration => {
                    unreachable!("declarations are not statements")
                }
            };
        }

        // `else` is contextual too: an ordinary call such as `else()` remains
        // an identifier expression, while `else {` and `else if` can only be
        // detached continuations of a conditional statement.
        if self.current_tokens_begin_else_clause() {
            return Err(self.error_at_current(
                "unexpected `else` without a matching `if`",
                "this `else` does not continue a preceding conditional",
            ));
        }

        // Contextual spellings registered for another grammar category remain
        // ordinary identifiers here. Only a statement construct selected above
        // claims its introducer before the expression grammar gets a chance.
        if !self.current_token_can_start_primary_expression() {
            return Err(self.error_at_current(
                "expected a statement",
                "this token cannot start a statement",
            ));
        }

        self.parse_expression_statement()
            .map(StatementSyntax::Expression)
    }

    fn parse_expression_statement(&mut self) -> Result<ExpressionStatementSyntax, ParseError> {
        let expression = self.parse_expression()?;
        let terminator = self.parse_statement_terminator()?;
        let end_span = match &terminator {
            StatementTerminatorSyntax::Semicolon(semicolon) => semicolon.span(),
            StatementTerminatorSyntax::Implicit => expression.span(),
        };
        let span = span_between(expression.span(), end_span);

        Ok(ExpressionStatementSyntax {
            span,
            expression,
            terminator,
        })
    }

    /// Parses one source-exact statement conditional as a flat arm sequence.
    ///
    /// `if` has already been claimed by statement lookahead. Each condition
    /// uses the ordinary expression grammar, while the following `{` provides
    /// its unambiguous boundary. Repeated clauses are accumulated rather than
    /// recursively fabricating nested statements, so the CST retains every
    /// written `else if` token pair directly.
    fn parse_if_statement(&mut self) -> Result<IfStatementSyntax, ParseError> {
        self.context_stack.push("while parsing an `if` statement");

        let result = (|| {
            let if_token = self.expect_contextual_identifier("if", "`if`")?;
            let condition = self.parse_conditional_condition(false)?;
            let then_block = self.parse_conditional_block(
                "expected a block after conditional condition",
                "expected `{` to begin the conditional body",
            )?;
            let mut else_if_clauses = Vec::new();
            let mut else_clause = None;

            while self.current_else_belongs_to_conditional_chain() {
                let else_token = self.consume_current_token()?;
                if self.current_token_is_contextual_identifier("if") {
                    let repeated_if_token = self.consume_current_token()?;
                    let condition = self.parse_conditional_condition(true)?;
                    let body = self.parse_conditional_block(
                        "expected a block after conditional condition",
                        "expected `{` to begin the conditional body",
                    )?;
                    let span = span_between(else_token.span(), body.span());
                    else_if_clauses.push(ElseIfClauseSyntax {
                        span,
                        else_token,
                        if_token: repeated_if_token,
                        condition,
                        body,
                    });
                    continue;
                }

                let body = self.parse_conditional_block(
                    "expected a block after `else`",
                    "expected `{` to begin the else body",
                )?;
                let span = span_between(else_token.span(), body.span());
                else_clause = Some(ElseClauseSyntax {
                    span,
                    else_token,
                    body,
                });
                break;
            }

            let end_span = else_clause.as_ref().map_or_else(
                || {
                    else_if_clauses
                        .last()
                        .map_or_else(|| then_block.span(), ElseIfClauseSyntax::span)
                },
                ElseClauseSyntax::span,
            );
            Ok(IfStatementSyntax {
                span: span_between(if_token.span(), end_span),
                if_token,
                condition,
                then_block,
                else_if_clauses,
                else_clause,
            })
        })();

        self.context_stack.pop();
        result
    }

    /// Parses the ordinary expression controlling one conditional arm.
    fn parse_conditional_condition(
        &mut self,
        is_else_if: bool,
    ) -> Result<ExpressionSyntax, ParseError> {
        if self.current_token_is_contextual_identifier("let") {
            return Err(self.error_at_current(
                "binding conditions are not implemented yet",
                "this initial conditional subset accepts an ordinary expression condition",
            ));
        }
        if !self.current_token_can_start_primary_expression() {
            let (message, label) = if is_else_if {
                (
                    "expected a condition after `else if`",
                    "this `else if` has no condition expression",
                )
            } else {
                (
                    "expected a condition after `if`",
                    "this `if` has no condition expression",
                )
            };
            return Err(self.error_at_current(message, label));
        }

        self.parse_expression()
    }

    /// Requires a braced block with construct-specific diagnostic wording.
    fn parse_conditional_block(
        &mut self,
        message: &'static str,
        label: &'static str,
    ) -> Result<BlockSyntax, ParseError> {
        if self.current_token_kind() != Some(&TokenKind::LeftBrace) {
            return Err(self.error_at_current(message, label));
        }
        self.parse_block()
    }

    /// Parses one source-exact simple binding statement.
    ///
    /// Statement recognition has already selected the registered `let`
    /// introducer. Parsing then separates the receiver pattern, its optional
    /// whole-pattern ascription, and the initializer so later phases never need
    /// to reconstruct those boundaries from a flat token sequence.
    ///
    fn parse_binding_statement(&mut self) -> Result<BindingStatementSyntax, ParseError> {
        let introducer = self.expect_token_kind(TokenKind::Identifier, "binding introducer")?;
        let pattern = self.parse_simple_binding_pattern()?;
        let equals = self.expect_token_kind(TokenKind::Equals, "`=` after binding pattern")?;
        if !self.current_token_can_start_primary_expression() {
            return Err(self.error_at_span(
                equals.span(),
                "expected a binding initializer",
                "this `=` has no initializer expression",
            ));
        }
        let initializer = self.parse_expression()?;
        let terminator = self.parse_statement_terminator()?;
        let end_span = match &terminator {
            StatementTerminatorSyntax::Semicolon(semicolon) => semicolon.span(),
            StatementTerminatorSyntax::Implicit => initializer.span(),
        };
        let span = span_between(introducer.span(), end_span);

        Ok(BindingStatementSyntax {
            span,
            introducer,
            pattern,
            equals,
            initializer,
            terminator,
        })
    }

    /// Parses the shared identifier-or-wildcard binding-pattern subset.
    ///
    /// The optional type expression uses the ordinary expression grammar. The
    /// following `=` is not an expression operator, so it provides an exact
    /// natural boundary without a second type-expression parser.
    ///
    fn parse_simple_binding_pattern(&mut self) -> Result<SimpleBindingPatternSyntax, ParseError> {
        let atom = match self.current_token_kind() {
            Some(TokenKind::Identifier) => {
                let name = self.consume_current_token()?;
                SimpleBindingPatternAtomSyntax::Identifier(
                    self.validate_user_defined_name(name, "binding name")?,
                )
            }
            Some(TokenKind::Wildcard) => {
                SimpleBindingPatternAtomSyntax::Wildcard(self.consume_current_token()?)
            }
            _ => {
                return Err(self.error_at_current(
                    "expected a simple binding pattern",
                    "expected an identifier or `_` after the binding introducer",
                ));
            }
        };

        if !matches!(
            self.current_token_kind(),
            Some(TokenKind::Colon | TokenKind::Equals)
        ) {
            return Err(self.error_at_current(
                "expected `:` or `=` after binding pattern",
                "this token cannot continue a simple binding pattern",
            ));
        }

        let type_ascription = if self.current_token_kind() == Some(&TokenKind::Colon) {
            let colon = self.consume_current_token()?;
            if !self.current_token_can_start_primary_expression() {
                return Err(self.error_at_span(
                    colon.span(),
                    "expected a type expression after `:`",
                    "this binding-pattern ascription has no type expression",
                ));
            }
            let type_expression = self.parse_expression()?;
            let span = span_between(colon.span(), type_expression.span());
            Some(BindingPatternTypeAscriptionSyntax {
                span,
                colon,
                type_expression,
            })
        } else {
            None
        };
        let end_span = type_ascription
            .as_ref()
            .map_or_else(|| atom.span(), BindingPatternTypeAscriptionSyntax::span);
        let span = span_between(atom.span(), end_span);

        Ok(SimpleBindingPatternSyntax {
            span,
            atom,
            type_ascription,
        })
    }

    fn parse_scrap_reference_statement(
        &mut self,
    ) -> Result<ScrapReferenceStatementSyntax, ParseError> {
        let reference = self.parse_scrap_reference()?;
        let terminator = self.parse_statement_terminator()?;
        let span = match &terminator {
            StatementTerminatorSyntax::Semicolon(semicolon) => {
                span_between(reference.span(), semicolon.span())
            }
            StatementTerminatorSyntax::Implicit => reference.span(),
        };

        Ok(ScrapReferenceStatementSyntax {
            span,
            reference,
            terminator,
        })
    }

    fn parse_return_statement(&mut self) -> Result<ReturnStatementSyntax, ParseError> {
        let return_token = self.expect_token_kind(TokenKind::Identifier, "`return`")?;
        let expression = if self.next_token_can_end_statement() {
            None
        } else {
            Some(self.parse_expression()?)
        };
        let terminator = self.parse_statement_terminator()?;
        let span = match (&expression, &terminator) {
            (_, StatementTerminatorSyntax::Semicolon(semicolon)) => {
                span_between(return_token.span(), semicolon.span())
            }
            (Some(expression), StatementTerminatorSyntax::Implicit) => {
                span_between(return_token.span(), expression.span())
            }
            (None, StatementTerminatorSyntax::Implicit) => return_token.span(),
        };

        Ok(ReturnStatementSyntax {
            span,
            return_token,
            expression,
            terminator,
        })
    }

    fn parse_expression(&mut self) -> Result<ExpressionSyntax, ParseError> {
        self.parse_type_ascription(ExpressionBoundary::Ordinary)
    }

    fn parse_expression_before_closing_angle(&mut self) -> Result<ExpressionSyntax, ParseError> {
        self.parse_type_ascription(ExpressionBoundary::ClosingAngle)
    }

    /// Parses the one language-defined infix form above symbolic operators.
    ///
    /// The left side first collects its complete unresolved symbolic sequence.
    /// The destination remains postfix syntax so a specialization such as
    /// `Wrapper<Int>` stays intact without allowing another low-precedence
    /// operation to associate through this non-associative boundary.
    fn parse_type_ascription(
        &mut self,
        boundary: ExpressionBoundary,
    ) -> Result<ExpressionSyntax, ParseError> {
        let operand = self.parse_infix_operator_sequence(boundary)?;
        if !self.current_token_is_contextual_identifier("as") {
            return Ok(operand);
        }

        let as_token = self.consume_current_token()?;
        if !self.current_token_can_start_primary_expression() {
            return Err(self.error_at_span(
                as_token.span(),
                "expected a type expression after `as`",
                "this ascription has no destination type",
            ));
        }

        let type_expression = self.parse_postfix_expression()?;
        if self.current_token_is_contextual_identifier("as") {
            return Err(self.error_at_current(
                "chained type ascriptions are not allowed",
                "a second `as` cannot follow a type ascription",
            ));
        }

        let span = span_between(operand.span(), type_expression.span());
        Ok(ExpressionSyntax::TypeAscription(Box::new(
            TypeAscriptionExpressionSyntax {
                span,
                operand,
                as_token,
                type_expression,
            },
        )))
    }

    /// Parses the postfix operands of one unresolved infix sequence.
    ///
    /// Keeping postfix construction below infix collection ensures that a
    /// source form such as `f<T>(x) + y.member` exposes two complete operands,
    /// while leaving precedence and associativity entirely unresolved.
    fn parse_infix_operator_sequence(
        &mut self,
        boundary: ExpressionBoundary,
    ) -> Result<ExpressionSyntax, ParseError> {
        let first_operand = self.parse_postfix_expression()?;
        if self.infix_sequence_ends_at(boundary)
            || self.current_token_kind() != Some(&TokenKind::Operator)
        {
            return Ok(first_operand);
        }

        let first_span = first_operand.span();
        let mut operands = vec![first_operand];
        let mut operators = Vec::new();
        let last_span = loop {
            operators.push(self.consume_current_token()?);
            let operand = self.parse_postfix_expression()?;
            let operand_span = operand.span();
            operands.push(operand);

            if self.infix_sequence_ends_at(boundary)
                || self.current_token_kind() != Some(&TokenKind::Operator)
            {
                break operand_span;
            }
        };

        debug_assert_eq!(operators.len() + 1, operands.len());
        Ok(ExpressionSyntax::InfixOperatorSequence(Box::new(
            InfixOperatorSequenceExpressionSyntax {
                span: span_between(first_span, last_span),
                operands,
                operators,
            },
        )))
    }

    fn infix_sequence_ends_at(&self, boundary: ExpressionBoundary) -> bool {
        boundary == ExpressionBoundary::ClosingAngle
            && self.current_token_starts_with_closing_angle()
    }

    fn parse_postfix_expression(&mut self) -> Result<ExpressionSyntax, ParseError> {
        let mut expression = self.parse_primary_expression()?;

        loop {
            expression = if self.current_token_kind() == Some(&TokenKind::LeftParenthesis) {
                ExpressionSyntax::Call(Box::new(self.parse_call_expression(expression)?))
            } else if self.current_token_starts_with_opening_angle() {
                ExpressionSyntax::GenericApplication(Box::new(
                    self.parse_generic_application_expression(expression)?,
                ))
            } else if self.current_token_kind() == Some(&TokenKind::Dot) {
                ExpressionSyntax::MemberAccess(Box::new(
                    self.parse_member_access_expression(expression)?,
                ))
            } else {
                break;
            };
        }

        Ok(expression)
    }

    fn parse_primary_expression(&mut self) -> Result<ExpressionSyntax, ParseError> {
        match self.current_token_kind() {
            Some(TokenKind::LeftParenthesis) => self.parse_parenthesized_or_tuple_expression(),
            Some(TokenKind::IntegerLiteral) => {
                let token = self.consume_current_token()?;
                Ok(ExpressionSyntax::IntegerLiteral(LiteralExpressionSyntax {
                    token,
                }))
            }
            Some(TokenKind::StringLiteral) => {
                let token = self.consume_current_token()?;
                Ok(ExpressionSyntax::StringLiteral(LiteralExpressionSyntax {
                    token,
                }))
            }
            Some(TokenKind::LeftBracket) => self
                .parse_empty_array_literal_expression()
                .map(Box::new)
                .map(ExpressionSyntax::EmptyArrayLiteral),
            Some(TokenKind::Identifier) => {
                let name = self.consume_current_token()?;
                if matches!(name.text(), "true" | "false") {
                    let value = name.text() == "true";
                    Ok(ExpressionSyntax::BooleanLiteral(
                        BooleanLiteralExpressionSyntax { token: name, value },
                    ))
                } else if name.text() == "if"
                    && !self.current_token_starts_line()
                    && self.current_token_kind() != Some(&TokenKind::LeftParenthesis)
                    && self.current_token_can_start_primary_expression()
                {
                    Err(self.error_at_span(
                        name.span(),
                        "expression-position conditionals are not implemented yet",
                        "this initial conditional subset accepts `if` only as a statement",
                    ))
                } else if matches!(name.text(), "some" | "any")
                    && !self.current_token_starts_line()
                    && self.current_token_can_start_primary_expression()
                {
                    let operand = self.parse_postfix_expression()?;
                    let span = span_between(name.span(), operand.span());
                    if name.text() == "some" {
                        Ok(ExpressionSyntax::Some(Box::new(SomeExpressionSyntax {
                            span,
                            some_token: name,
                            operand,
                        })))
                    } else {
                        Ok(ExpressionSyntax::Any(Box::new(AnyExpressionSyntax {
                            span,
                            any_token: name,
                            operand,
                        })))
                    }
                } else {
                    Ok(ExpressionSyntax::Identifier(IdentifierExpressionSyntax {
                        name,
                    }))
                }
            }
            _ => Err(self.error_at_current(
                "expected an expression",
                "this token cannot start an expression",
            )),
        }
    }

    /// Parses the two implemented meanings of a parenthesis-delimited prefix.
    ///
    /// Empty parentheses are the zero-element tuple that denotes Unit. A
    /// nonempty pair instead groups one complete expression, including an
    /// independently collected infix sequence. A comma distinguishes the
    /// still-unsupported nonempty tuple grammar after that first expression;
    /// diagnosing it here avoids misrepresenting a tuple as grouping.
    ///
    fn parse_parenthesized_or_tuple_expression(&mut self) -> Result<ExpressionSyntax, ParseError> {
        let left_parenthesis =
            self.expect_token_kind(TokenKind::LeftParenthesis, "opening parenthesis")?;
        if self.current_token_kind() == Some(&TokenKind::RightParenthesis) {
            let right_parenthesis = self.consume_current_token()?;
            let span = span_between(left_parenthesis.span(), right_parenthesis.span());

            return Ok(ExpressionSyntax::Tuple(Box::new(TupleExpressionSyntax {
                span,
                left_parenthesis,
                elements: Vec::new(),
                comma_tokens: Vec::new(),
                right_parenthesis,
            })));
        }

        let expression = self.parse_expression()?;
        if self.current_token_kind() == Some(&TokenKind::Comma) {
            return Err(self.error_at_current(
                "non-empty tuple expressions are not implemented yet",
                "this comma starts a non-empty tuple",
            ));
        }
        if self.current_token_kind() != Some(&TokenKind::RightParenthesis) {
            return Err(self.error_at_current(
                "expected `)` to close parenthesized expression",
                "this parenthesized expression has no closing delimiter",
            ));
        }
        let right_parenthesis = self.consume_current_token()?;
        let span = span_between(left_parenthesis.span(), right_parenthesis.span());

        Ok(ExpressionSyntax::Parenthesized(Box::new(
            ParenthesizedExpressionSyntax {
                span,
                left_parenthesis,
                expression,
                right_parenthesis,
            },
        )))
    }

    fn parse_empty_array_literal_expression(
        &mut self,
    ) -> Result<EmptyArrayLiteralExpressionSyntax, ParseError> {
        let left_bracket =
            self.expect_token_kind(TokenKind::LeftBracket, "opening array bracket")?;
        if self.current_token_kind() != Some(&TokenKind::RightBracket) {
            return Err(self.error_at_current(
                "expected an empty array literal",
                "the prototype currently supports only `[]`; non-empty array and dictionary literals are not implemented yet",
            ));
        }
        let right_bracket = self.consume_current_token()?;
        let span = span_between(left_bracket.span(), right_bracket.span());

        Ok(EmptyArrayLiteralExpressionSyntax {
            span,
            left_bracket,
            right_bracket,
        })
    }

    fn parse_call_expression(
        &mut self,
        callee: ExpressionSyntax,
    ) -> Result<CallExpressionSyntax, ParseError> {
        let left_parenthesis =
            self.expect_token_kind(TokenKind::LeftParenthesis, "opening call parenthesis")?;
        let mut arguments = Vec::new();
        let mut comma_tokens = Vec::new();

        if self.current_token_kind() != Some(&TokenKind::RightParenthesis) {
            loop {
                arguments.push(self.parse_expression()?);

                if self.current_token_kind() != Some(&TokenKind::Comma) {
                    break;
                }

                comma_tokens.push(self.consume_current_token()?);
            }
        }

        let right_parenthesis =
            self.expect_token_kind(TokenKind::RightParenthesis, "closing call parenthesis")?;
        let span = span_between(callee.span(), right_parenthesis.span());

        Ok(CallExpressionSyntax {
            span,
            callee,
            left_parenthesis,
            arguments,
            comma_tokens,
            right_parenthesis,
        })
    }

    fn parse_generic_application_expression(
        &mut self,
        base: ExpressionSyntax,
    ) -> Result<GenericApplicationExpressionSyntax, ParseError> {
        let left_angle = self.consume_opening_angle("opening generic argument angle")?;
        let mut arguments = Vec::new();
        let mut comma_tokens = Vec::new();

        if !self.current_token_starts_with_closing_angle() {
            loop {
                arguments.push(self.parse_expression_before_closing_angle()?);

                if self.current_token_kind() != Some(&TokenKind::Comma) {
                    break;
                }

                comma_tokens.push(self.consume_current_token()?);
                if self.current_token_starts_with_closing_angle() {
                    break;
                }
            }
        }

        let right_angle = self.consume_closing_angle("closing generic argument angle")?;
        let span = span_between(base.span(), right_angle.span());

        Ok(GenericApplicationExpressionSyntax {
            span,
            base,
            left_angle,
            arguments,
            comma_tokens,
            right_angle,
        })
    }

    fn parse_member_access_expression(
        &mut self,
        base: ExpressionSyntax,
    ) -> Result<MemberAccessExpressionSyntax, ParseError> {
        let dot = self.expect_token_kind(TokenKind::Dot, "member-access dot")?;
        let member = match self.current_token_kind() {
            Some(TokenKind::Identifier | TokenKind::IntegerLiteral) => {
                self.consume_current_token()?
            }
            _ => {
                return Err(self.error_at_current(
                    "expected a member name",
                    "expected an identifier or positional integer after `.`",
                ));
            }
        };
        let span = span_between(base.span(), member.span());

        Ok(MemberAccessExpressionSyntax {
            span,
            base,
            dot,
            member,
        })
    }

    fn parse_scrap_reference(&mut self) -> Result<ScrapReferenceSyntax, ParseError> {
        let token = self.expect_token_kind(TokenKind::ScrapReference, "scrap reference")?;
        let raw_name = raw_scrap_reference_name(token.text()).to_owned();

        Ok(ScrapReferenceSyntax { token, raw_name })
    }

    fn parse_statement_terminator(&mut self) -> Result<StatementTerminatorSyntax, ParseError> {
        if self.current_token_kind() == Some(&TokenKind::Semicolon) {
            let semicolon = self.consume_current_token()?;
            return Ok(StatementTerminatorSyntax::Semicolon(semicolon));
        }

        if self.next_token_can_end_statement() {
            return Ok(StatementTerminatorSyntax::Implicit);
        }

        Err(self.error_at_current(
            "expected statement terminator",
            "expected `;`, a line break, a closing delimiter, or end of input",
        ))
    }

    fn parse_declaration_terminator(&mut self) -> Result<DeclarationTerminatorSyntax, ParseError> {
        if self.current_token_kind() == Some(&TokenKind::Semicolon) {
            let semicolon = self.consume_current_token()?;
            return Ok(DeclarationTerminatorSyntax::Semicolon(semicolon));
        }

        if self.is_at_end()
            || self.current_token_kind() == Some(&TokenKind::RightBrace)
            || self.current_token_starts_line()
        {
            return Ok(DeclarationTerminatorSyntax::Implicit);
        }

        Err(self.error_at_current(
            "expected declaration terminator",
            "expected `;`, a line break, or end of input",
        ))
    }

    fn parse_interface_requirement_terminator(
        &mut self,
    ) -> Result<DeclarationTerminatorSyntax, ParseError> {
        if self.current_token_kind() == Some(&TokenKind::Semicolon) {
            return self
                .consume_current_token()
                .map(DeclarationTerminatorSyntax::Semicolon);
        }

        if self.is_at_end()
            || self.current_token_kind() == Some(&TokenKind::RightBrace)
            || self.current_token_starts_line()
        {
            return Ok(DeclarationTerminatorSyntax::Implicit);
        }

        Err(self.error_at_current(
            "expected interface requirement terminator",
            "expected `;`, a line break, or the interface's closing brace",
        ))
    }

    fn current_token_can_start_primary_expression(&self) -> bool {
        matches!(
            self.current_token_kind(),
            Some(
                TokenKind::Identifier
                    | TokenKind::IntegerLiteral
                    | TokenKind::StringLiteral
                    | TokenKind::LeftParenthesis
                    | TokenKind::LeftBracket
            )
        )
    }

    fn next_token_can_end_statement(&self) -> bool {
        if self.is_at_end() {
            return true;
        }

        if matches!(
            self.current_token_kind(),
            Some(TokenKind::RightBrace | TokenKind::RightBracket | TokenKind::RightParenthesis)
        ) {
            return true;
        }

        self.current_token_starts_line()
    }

    fn construct_for_lookahead(&self, category: SyntaxCategory) -> Option<SyntaxConstruct> {
        if self.current_token_kind() != Some(&TokenKind::Identifier) {
            return None;
        }

        self.registry
            .construct_for(self.current_token_text()?, category)
    }

    fn current_token_is_contextual_identifier(&self, spelling: &str) -> bool {
        self.current_token_kind() == Some(&TokenKind::Identifier)
            && self.current_token_text() == Some(spelling)
    }

    /// Reports whether the current tokens have the shape of an `else` clause.
    ///
    /// An identifier spelled `else` remains ordinary identifier syntax when
    /// followed by another expression suffix, as in `else()`. Centralizing the
    /// exact `else {` / `else if` lookahead keeps detached-clause diagnostics
    /// and conditional-chain parsing from disagreeing about when the contextual
    /// word belongs to statement grammar.
    fn current_tokens_begin_else_clause(&self) -> bool {
        self.current_token_is_contextual_identifier("else")
            && (self.next_token_kind() == Some(&TokenKind::LeftBrace)
                || self.next_token_is_contextual_identifier("if"))
    }

    /// Reports whether `else` belongs to the conditional that just ended.
    ///
    /// Immediately after an `if` arm, a bare `else` claims clause grammar even
    /// when its required block is missing, so the parser can diagnose that
    /// omission at the following token. A spelling that can continue an
    /// identifier expression instead begins the next statement; this preserves
    /// calls, member access, generic application, infix use, and type ascription
    /// of an ordinary identifier named `else`.
    fn current_else_belongs_to_conditional_chain(&self) -> bool {
        self.current_token_is_contextual_identifier("else")
            && !self.next_token_can_continue_identifier_expression()
    }

    fn expect_contextual_identifier(
        &mut self,
        spelling: &str,
        expected_description: &'static str,
    ) -> Result<SyntaxToken, ParseError> {
        if self.current_token_is_contextual_identifier(spelling) {
            return self.consume_current_token();
        }

        Err(self.error_at_current(
            format!("expected {expected_description}"),
            format!("expected {expected_description} here"),
        ))
    }

    /// Consumes an ordinary user-defined name, excluding built-in literals.
    ///
    /// The lexer intentionally keeps literal words identifier-shaped. Name
    /// grammar therefore performs the reservation after its position has been
    /// selected. Future external-label parsing can classify its label position
    /// first and deliberately bypass this user-binding restriction.
    fn expect_user_defined_name(&mut self, role: &'static str) -> Result<SyntaxToken, ParseError> {
        let name = self.expect_token_kind(TokenKind::Identifier, role)?;
        self.validate_user_defined_name(name, role)
    }

    fn validate_user_defined_name(
        &self,
        name: SyntaxToken,
        role: &'static str,
    ) -> Result<SyntaxToken, ParseError> {
        if matches!(name.text(), "true" | "false") {
            return Err(self.error_at_span(
                name.span(),
                format!(
                    "built-in literal `{}` cannot be used as the {role}",
                    name.text()
                ),
                "choose a name other than the reserved Boolean literal",
            ));
        }
        Ok(name)
    }

    fn expect_token_kind(
        &mut self,
        expected_kind: TokenKind,
        expected_description: &'static str,
    ) -> Result<SyntaxToken, ParseError> {
        if self.current_token_kind() == Some(&expected_kind) {
            return self.consume_current_token();
        }

        Err(self.error_at_current(
            format!("expected {expected_description}"),
            format!("expected {expected_description} here"),
        ))
    }

    fn consume_opening_angle(
        &mut self,
        expected_description: &'static str,
    ) -> Result<SyntaxToken, ParseError> {
        if !self.current_token_starts_with_opening_angle() {
            return Err(self.error_at_current(
                format!("expected {expected_description}"),
                "expected `<` here",
            ));
        }

        self.consume_leading_angle('<')
    }

    fn consume_closing_angle(
        &mut self,
        expected_description: &'static str,
    ) -> Result<SyntaxToken, ParseError> {
        if !self.current_token_starts_with_closing_angle() {
            return Err(self.error_at_current(
                format!("expected {expected_description}"),
                "expected `>` here",
            ));
        }

        self.consume_leading_angle('>')
    }

    /// Consumes one ASCII angle from the current maximal-munch operator.
    ///
    /// The returned token and any pending suffix share a lexical origin but
    /// cover disjoint source and origin subranges.  Trivia remains attached to
    /// the one lexical token and is never manufactured between fragments.
    fn consume_leading_angle(&mut self, angle: char) -> Result<SyntaxToken, ParseError> {
        let token = self.consume_current_token()?;
        let angle_text = angle.to_string();
        if token.text() == angle_text {
            return Ok(token);
        }

        let fragment_start = token.origin.fragment_start;
        let leading_end = fragment_start + 1;
        let leading_span = Span::new(
            token.span.source_id(),
            token.span.start(),
            BytePosition::new(token.span.start().offset() + 1),
        )
        .expect("a leading ASCII angle should form a valid source span");
        let remainder_text = token.text[1..].to_owned();
        let remainder_kind = if remainder_text == "=" {
            TokenKind::Equals
        } else {
            TokenKind::Operator
        };
        let remainder_span =
            Span::new(token.span.source_id(), leading_span.end(), token.span.end())
                .expect("an operator suffix should form a valid source span");
        self.pending_token_fragment = Some(SyntaxToken {
            origin: SyntaxTokenOrigin {
                lexical_token_index: token.origin.lexical_token_index,
                fragment_start: leading_end,
                fragment_end: token.origin.fragment_end,
            },
            kind: remainder_kind,
            text: remainder_text,
            span: remainder_span,
        });

        Ok(SyntaxToken {
            origin: SyntaxTokenOrigin {
                lexical_token_index: token.origin.lexical_token_index,
                fragment_start,
                fragment_end: leading_end,
            },
            kind: TokenKind::Operator,
            text: angle_text,
            span: leading_span,
        })
    }

    fn consume_current_token(&mut self) -> Result<SyntaxToken, ParseError> {
        if self.is_at_end() {
            return Err(self.error_at_current("unexpected end of input", "expected a token here"));
        }

        if let Some(token) = self.pending_token_fragment.take() {
            return Ok(token);
        }

        let token = syntax_token_at(self.lexed_code_block, self.cursor);

        self.cursor += 1;

        Ok(token)
    }

    fn current_token_kind(&self) -> Option<&TokenKind> {
        if let Some(token) = &self.pending_token_fragment {
            return Some(token.kind());
        }

        self.current_token_info().map(|info| match info.kind() {
            LexemeKind::Token(kind) => kind,
            LexemeKind::Trivia(_) => unreachable!("attached parser tokens are not trivia"),
        })
    }

    /// Returns the kind after the current unsplit lexical token.
    ///
    /// Statement lookahead uses this only before angle-token fragmentation can
    /// begin. Keeping it narrow avoids introducing a second general cursor.
    fn next_token_kind(&self) -> Option<&TokenKind> {
        match self.next_token_info()?.kind() {
            LexemeKind::Token(kind) => Some(kind),
            LexemeKind::Trivia(_) => unreachable!("attached parser tokens are not trivia"),
        }
    }

    /// Tests the identifier spelling after the current unsplit lexical token.
    fn next_token_is_contextual_identifier(&self, expected: &str) -> bool {
        self.next_token_info().is_some_and(|info| {
            info.kind() == &LexemeKind::Token(TokenKind::Identifier) && info.text() == expected
        })
    }

    /// Reports whether the next token can extend the current identifier.
    fn next_token_can_continue_identifier_expression(&self) -> bool {
        matches!(
            self.next_token_kind(),
            Some(TokenKind::LeftParenthesis | TokenKind::Dot | TokenKind::Operator)
        ) || self.next_token_is_contextual_identifier("as")
    }

    /// Returns the next token's lexical information without escaping this parser's range.
    fn next_token_info(&self) -> Option<&lace_lex::LexemeInfo> {
        if self.pending_token_fragment.is_some() {
            return None;
        }
        let next_cursor = self.cursor.checked_add(1)?;
        if next_cursor >= self.range.end() {
            return None;
        }
        let token = &self.lexed_code_block.tokens()[next_cursor];
        Some(self.lexed_code_block.lexeme_info(token.raw_token()))
    }

    fn current_token_text(&self) -> Option<&str> {
        if let Some(token) = &self.pending_token_fragment {
            return Some(token.text());
        }

        self.current_token_info().map(|info| info.text())
    }

    fn current_token_starts_with_opening_angle(&self) -> bool {
        self.current_token_kind() == Some(&TokenKind::Operator)
            && self
                .current_token_text()
                .is_some_and(|text| text.starts_with('<'))
    }

    fn current_token_starts_with_closing_angle(&self) -> bool {
        self.current_token_kind() == Some(&TokenKind::Operator)
            && self
                .current_token_text()
                .is_some_and(|text| text.starts_with('>'))
    }

    fn current_token_info(&self) -> Option<&lace_lex::LexemeInfo> {
        if self.pending_token_fragment.is_some() || self.cursor >= self.range.end() {
            return None;
        }

        let token = &self.lexed_code_block.tokens()[self.cursor];

        Some(self.lexed_code_block.lexeme_info(token.raw_token()))
    }

    fn current_token_starts_line(&self) -> bool {
        if self.pending_token_fragment.is_some()
            || self.is_at_end()
            || self.cursor == self.range.start()
        {
            return false;
        }

        self.lexed_code_block.tokens()[self.cursor]
            .leading_trivia()
            .iter()
            .any(|trivia| trivia_starts_line(self.lexed_code_block, *trivia))
    }

    fn is_at_end(&self) -> bool {
        self.pending_token_fragment.is_none() && self.cursor >= self.range.end()
    }

    fn error_at_current(&self, message: impl Into<String>, label: impl Into<String>) -> ParseError {
        self.error_at_span(self.current_span(), message, label)
    }

    fn error_at_span(
        &self,
        span: Span,
        message: impl Into<String>,
        label: impl Into<String>,
    ) -> ParseError {
        let mut diagnostic =
            Diagnostic::new(Severity::Error, message, Label::new(span, label.into()));

        for context in self.context_stack.iter().rev() {
            diagnostic = diagnostic.with_note(*context);
        }

        ParseError {
            diagnostic: Box::new(diagnostic),
        }
    }

    fn current_span(&self) -> Span {
        if let Some(token) = &self.pending_token_fragment {
            return token.span();
        }

        if !self.is_at_end() {
            return self.lexed_code_block.tokens()[self.cursor]
                .raw_token()
                .span();
        }

        empty_span_at(
            self.lexed_code_block.span().source_id(),
            empty_position_at_cursor(self.lexed_code_block, self.cursor),
        )
    }
}

fn syntax_token_at(lexed_code_block: &LexedCodeBlock, token_index: usize) -> SyntaxToken {
    let token = &lexed_code_block.tokens()[token_index];
    let info = lexed_code_block.lexeme_info(token.raw_token());
    let LexemeKind::Token(kind) = info.kind() else {
        unreachable!("attached parser tokens are not trivia");
    };

    SyntaxToken {
        origin: SyntaxTokenOrigin {
            lexical_token_index: token_index,
            fragment_start: 0,
            fragment_end: info.text().len(),
        },
        kind: kind.clone(),
        text: info.text().to_owned(),
        span: token.raw_token().span(),
    }
}

fn range_span(lexed_code_block: &LexedCodeBlock, range: TokenRange) -> Span {
    if range.is_empty() {
        return empty_span_at(
            lexed_code_block.span().source_id(),
            empty_position_at_cursor(lexed_code_block, range.start()),
        );
    }

    let first_span = lexed_code_block.tokens()[range.start()].raw_token().span();
    let last_span = lexed_code_block.tokens()[range.end() - 1]
        .raw_token()
        .span();

    span_between(first_span, last_span)
}

fn span_between(start_span: Span, end_span: Span) -> Span {
    Span::new(start_span.source_id(), start_span.start(), end_span.end())
        .expect("parser spans should stay within one source file")
}

fn empty_span_at(source_id: lace_source::SourceID, position: BytePosition) -> Span {
    Span::new(source_id, position, position).expect("empty parser span should be valid")
}

fn empty_position_at_cursor(lexed_code_block: &LexedCodeBlock, cursor: usize) -> BytePosition {
    if let Some(token) = lexed_code_block.tokens().get(cursor) {
        return token.raw_token().span().start();
    }

    if cursor > 0 {
        return lexed_code_block.tokens()[cursor - 1]
            .raw_token()
            .span()
            .end();
    }

    lexed_code_block.span().start()
}

fn trivia_starts_line(lexed_code_block: &LexedCodeBlock, trivia: lace_lex::RawLexeme) -> bool {
    let trivia_info = lexed_code_block.lexeme_info(trivia);

    match trivia_info.kind() {
        LexemeKind::Trivia(TriviaKind::LineBreak) => true,
        LexemeKind::Trivia(TriviaKind::BlockComment) => {
            trivia_info.text().contains('\n') || trivia_info.text().contains('\r')
        }
        LexemeKind::Trivia(TriviaKind::HorizontalWhitespace | TriviaKind::LineComment)
        | LexemeKind::Token(_) => false,
    }
}

fn raw_scrap_reference_name(text: &str) -> &str {
    text.strip_prefix("<<")
        .and_then(|text_after_opener| text_after_opener.strip_suffix(">>"))
        .expect("scrap reference token should be enclosed in << and >>")
}

fn range_out_of_bounds_error(lexed_code_block: &LexedCodeBlock, range: TokenRange) -> ParseError {
    let diagnostic = Diagnostic::new(
        Severity::Error,
        "token range extends past lexed code block",
        Label::new(
            lexed_code_block.span(),
            format!(
                "range ends at token {}, but the code block has {} tokens",
                range.end(),
                lexed_code_block.tokens().len()
            ),
        ),
    );

    ParseError {
        diagnostic: Box::new(diagnostic),
    }
}

fn resolved_statement_scrap_reference_not_found_error(
    reference_code_block_index: usize,
    reference: &ScrapReferenceStatementSyntax,
) -> ParseError {
    let diagnostic = Diagnostic::new(
        Severity::Error,
        "resolved scrap graph does not contain this statement reference",
        Label::new(
            reference.reference().span(),
            format!(
                "reference token {} in code block {} was not resolved",
                reference.reference().token().token_index(),
                reference_code_block_index
            ),
        ),
    );

    ParseError {
        diagnostic: Box::new(diagnostic),
    }
}

fn resolved_declaration_scrap_reference_not_found_error(
    reference_code_block_index: usize,
    reference: &ScrapReferenceSyntax,
) -> ParseError {
    let diagnostic = Diagnostic::new(
        Severity::Error,
        "resolved scrap graph does not contain this declaration reference",
        Label::new(
            reference.span(),
            format!(
                "reference token {} in code block {} was not resolved",
                reference.token().token_index(),
                reference_code_block_index
            ),
        ),
    );

    ParseError {
        diagnostic: Box::new(diagnostic),
    }
}

fn resolved_scrap_definition_code_block_out_of_bounds_error(
    code_block_index: usize,
    code_block_count: usize,
    span: Span,
) -> ParseError {
    let diagnostic = Diagnostic::new(
        Severity::Error,
        "resolved scrap definition refers to a missing code block",
        Label::new(
            span,
            format!(
                "definition refers to code block {code_block_index}, but only {code_block_count} code blocks were provided"
            ),
        ),
    );

    ParseError {
        diagnostic: Box::new(diagnostic),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_lex::lex_code_block;
    use lace_literate::{chunk_code_block, resolve_scraps_in_document, DocumentCodeBlock};
    use lace_source::{BytePosition, SourceFile, SourceID, SourceManager};

    #[test]
    fn parses_minimal_function_declaration() {
        let module = parse_source(
            "func main() -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        )
        .unwrap();

        assert_eq!(module.declarations().len(), 1);

        let DeclarationSyntax::Function(function) = &module.declarations()[0] else {
            panic!("module declaration should be a function");
        };

        assert_eq!(function.func_token().text(), "func");
        assert_eq!(function.name().text(), "main");
        assert_eq!(function.parameters().left_parenthesis().text(), "(");
        assert!(function.parameters().parameters().is_empty());
        assert!(function.parameters().comma_tokens().is_empty());
        assert_eq!(function.parameters().right_parenthesis().text(), ")");
        let ExpressionSyntax::Identifier(return_type) =
            function.return_type().unwrap().type_expression()
        else {
            panic!("the return type should be an identifier expression");
        };
        assert_eq!(return_type.name().text(), "Int32");
        assert_eq!(function.body().statements().len(), 1);

        let StatementSyntax::Return(statement) = &function.body().statements()[0] else {
            panic!("function body statement should be a return statement");
        };

        assert!(matches!(
            statement.terminator(),
            StatementTerminatorSyntax::Implicit
        ));

        let Some(ExpressionSyntax::IntegerLiteral(expression)) = statement.expression() else {
            panic!("return statement should contain an integer literal expression");
        };

        assert_eq!(expression.token().text(), "0");
    }

    #[test]
    fn parses_semicolon_terminated_call_expression() {
        let module = parse_source(
            "func main()\n\
             {\n\
                 return print(\"hello\", 0);\n\
             }\n",
        )
        .unwrap();
        let DeclarationSyntax::Function(function) = &module.declarations()[0] else {
            panic!("module declaration should be a function");
        };
        let StatementSyntax::Return(statement) = &function.body().statements()[0] else {
            panic!("function body statement should be a return statement");
        };

        assert!(matches!(
            statement.terminator(),
            StatementTerminatorSyntax::Semicolon(_)
        ));

        let Some(ExpressionSyntax::Call(call)) = statement.expression() else {
            panic!("return statement should contain a call expression");
        };
        let ExpressionSyntax::Identifier(callee) = call.callee() else {
            panic!("call callee should be an identifier expression");
        };

        assert_eq!(callee.name().text(), "print");
        assert_eq!(call.arguments().len(), 2);
        assert_eq!(call.comma_tokens().len(), 1);
        assert_eq!(call.comma_tokens()[0].text(), ",");
        assert!(matches!(
            call.arguments()[0],
            ExpressionSyntax::StringLiteral(_)
        ));
        assert!(matches!(
            call.arguments()[1],
            ExpressionSyntax::IntegerLiteral(_)
        ));
    }

    #[test]
    fn parses_declaration_position_scrap_reference() {
        let module = parse_source("<<module declarations>>\n").unwrap();

        assert_eq!(module.declarations().len(), 1);

        let DeclarationSyntax::ScrapReference(reference) = &module.declarations()[0] else {
            panic!("module declaration should be a scrap reference");
        };

        assert_eq!(reference.token().text(), "<<module declarations>>");
        assert_eq!(reference.raw_name(), "module declarations");
    }

    #[test]
    fn parses_statement_position_scrap_reference() {
        let module = parse_source(
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n",
        )
        .unwrap();
        let DeclarationSyntax::Function(function) = &module.declarations()[0] else {
            panic!("module declaration should be a function");
        };
        let StatementSyntax::ScrapReference(statement) = &function.body().statements()[0] else {
            panic!("function body statement should be a scrap reference");
        };

        assert!(matches!(
            statement.terminator(),
            StatementTerminatorSyntax::Implicit
        ));
        assert_eq!(statement.reference().raw_name(), "program body");
        assert_eq!(statement.reference().token().text(), "<<program body>>");
    }

    #[test]
    fn parses_statement_sequence_for_scrap_definition_body() {
        let (source_manager, source_id) = source_file(
            "<<program body>>=\n\
                 return 0\n",
        );
        let source = source_manager.source(source_id).unwrap();
        let lexed = lex_code_block(source, whole_file_span(source)).unwrap();
        let chunks = chunk_code_block(&lexed);
        let body = chunks.scrap_definitions()[0].body();
        let sequence = parse_statement_sequence(&lexed, body).unwrap();

        assert_eq!(sequence.statements().len(), 1);

        let StatementSyntax::Return(statement) = &sequence.statements()[0] else {
            panic!("scrap definition body should parse as a return statement");
        };
        let Some(ExpressionSyntax::IntegerLiteral(expression)) = statement.expression() else {
            panic!("return statement should contain an integer literal expression");
        };

        assert_eq!(expression.token().text(), "0");
    }

    #[test]
    fn parses_statement_sequence_scrap_references() {
        let (source_manager, source_id) = source_file(
            "return 0\n\
             <<after return>>\n",
        );
        let source = source_manager.source(source_id).unwrap();
        let lexed = lex_code_block(source, whole_file_span(source)).unwrap();
        let sequence =
            parse_statement_sequence(&lexed, TokenRange::new(0, lexed.tokens().len())).unwrap();

        assert_eq!(sequence.statements().len(), 2);
        assert!(matches!(
            sequence.statements()[0],
            StatementSyntax::Return(_)
        ));

        let StatementSyntax::ScrapReference(statement) = &sequence.statements()[1] else {
            panic!("second statement should parse as a scrap reference");
        };

        assert_eq!(statement.reference().raw_name(), "after return");
    }

    #[test]
    fn empty_statement_sequence_span_uses_the_empty_range_position() {
        let (source_manager, source_id) = source_file("return 0\n");
        let source = source_manager.source(source_id).unwrap();
        let lexed = lex_code_block(source, whole_file_span(source)).unwrap();
        let sequence = parse_statement_sequence(&lexed, TokenRange::new(1, 1)).unwrap();
        let expected_position = lexed.tokens()[1].raw_token().span().start();

        assert!(sequence.statements().is_empty());
        assert_eq!(sequence.span().start(), expected_position);
        assert_eq!(sequence.span().end(), expected_position);
    }

    #[test]
    fn rejects_declarations_in_statement_sequences() {
        let (source_manager, source_id) = source_file("func nested() {}\n");
        let source = source_manager.source(source_id).unwrap();
        let lexed = lex_code_block(source, whole_file_span(source)).unwrap();
        let error =
            parse_statement_sequence(&lexed, TokenRange::new(0, lexed.tokens().len())).unwrap_err();
        let diagnostic = error.diagnostic();

        assert_eq!(diagnostic.message(), "expected statement terminator");
        assert_eq!(
            diagnostic.primary().message(),
            "expected `;`, a line break, a closing delimiter, or end of input"
        );
    }

    #[test]
    fn parses_resolved_statement_scrap_reference_definition_bodies() {
        let lexed_code_blocks = lex_sources(&[
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n",
            "<<program body>>=\n\
                 return 0\n",
            "<<program body>>+=\n\
                 return 1\n",
        ]);
        let graph = resolve_lexed_code_blocks(&lexed_code_blocks).unwrap();
        let module = parse_first_module_chunk(&lexed_code_blocks[0]);
        let reference = first_statement_scrap_reference(&module);

        let parsed =
            parse_resolved_statement_scrap_reference(&lexed_code_blocks, &graph, 0, reference)
                .unwrap();

        assert_eq!(parsed.reference_code_block_index(), 0);
        assert_eq!(parsed.reference().reference().raw_name(), "program body");
        assert_eq!(parsed.definition_bodies().len(), 2);
        assert_eq!(parsed.definition_bodies()[0].code_block_index(), 1);
        assert_eq!(parsed.definition_bodies()[0].raw_name(), "program body");
        assert_eq!(parsed.definition_bodies()[1].code_block_index(), 2);

        let StatementSyntax::Return(first_return) =
            &parsed.definition_bodies()[0].body().statements()[0]
        else {
            panic!("first definition body should parse as a return statement");
        };
        let Some(ExpressionSyntax::IntegerLiteral(first_value)) = first_return.expression() else {
            panic!("first return should contain an integer literal");
        };

        assert_eq!(first_value.token().text(), "0");

        let StatementSyntax::Return(second_return) =
            &parsed.definition_bodies()[1].body().statements()[0]
        else {
            panic!("second definition body should parse as a return statement");
        };
        let Some(ExpressionSyntax::IntegerLiteral(second_value)) = second_return.expression()
        else {
            panic!("second return should contain an integer literal");
        };

        assert_eq!(second_value.token().text(), "1");
    }

    #[test]
    fn rejects_malformed_resolved_statement_scrap_definition_body() {
        let lexed_code_blocks = lex_sources(&[
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n",
            "<<program body>>=\n\
                 func nested() {}\n",
        ]);
        let graph = resolve_lexed_code_blocks(&lexed_code_blocks).unwrap();
        let module = parse_first_module_chunk(&lexed_code_blocks[0]);
        let reference = first_statement_scrap_reference(&module);

        let error =
            parse_resolved_statement_scrap_reference(&lexed_code_blocks, &graph, 0, reference)
                .unwrap_err();
        let diagnostic = error.diagnostic();

        assert_eq!(diagnostic.message(), "expected statement terminator");
        assert_eq!(
            diagnostic.primary().message(),
            "expected `;`, a line break, a closing delimiter, or end of input"
        );
        assert_eq!(diagnostic.secondary_labels().len(), 1);
        assert_eq!(
            diagnostic.secondary_labels()[0].message(),
            "scrap reference `program body` is parsed as statements here"
        );
        assert!(diagnostic.notes().iter().any(|note| {
            note.message() == "while parsing definition of statement scrap `program body`"
        }));
    }

    #[test]
    fn parses_resolved_declaration_scrap_reference_definition_bodies() {
        let lexed_code_blocks = lex_sources(&[
            "<<module declarations>>\n",
            "<<module declarations>>=\n\
             func helper() -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
            "<<module declarations>>+=\n\
             func other() -> Int32\n\
             {\n\
                 return 1\n\
             }\n",
        ]);
        let graph = resolve_lexed_code_blocks(&lexed_code_blocks).unwrap();
        let module = parse_first_module_chunk(&lexed_code_blocks[0]);
        let reference = first_declaration_scrap_reference(&module);

        let parsed =
            parse_resolved_declaration_scrap_reference(&lexed_code_blocks, &graph, 0, reference)
                .unwrap();

        assert_eq!(parsed.reference_code_block_index(), 0);
        assert_eq!(parsed.reference().raw_name(), "module declarations");
        assert_eq!(parsed.definition_modules().len(), 2);
        assert_eq!(parsed.definition_modules()[0].code_block_index(), 1);
        assert_eq!(
            first_function_name(parsed.definition_modules()[0].body()),
            "helper"
        );
        assert_eq!(parsed.definition_modules()[1].code_block_index(), 2);
        assert_eq!(
            first_function_name(parsed.definition_modules()[1].body()),
            "other"
        );
    }

    #[test]
    fn rejects_malformed_resolved_declaration_scrap_definition_body() {
        let lexed_code_blocks = lex_sources(&[
            "<<module declarations>>\n",
            "<<module declarations>>=\n\
                 return 0\n",
        ]);
        let graph = resolve_lexed_code_blocks(&lexed_code_blocks).unwrap();
        let module = parse_first_module_chunk(&lexed_code_blocks[0]);
        let reference = first_declaration_scrap_reference(&module);

        let error =
            parse_resolved_declaration_scrap_reference(&lexed_code_blocks, &graph, 0, reference)
                .unwrap_err();
        let diagnostic = error.diagnostic();

        assert_eq!(diagnostic.message(), "expected a declaration");
        assert_eq!(
            diagnostic.primary().message(),
            "this token cannot start a declaration"
        );
        assert_eq!(diagnostic.secondary_labels().len(), 1);
        assert_eq!(
            diagnostic.secondary_labels()[0].message(),
            "scrap reference `module declarations` is parsed as declarations here"
        );
        assert!(diagnostic.notes().iter().any(|note| {
            note.message() == "while parsing definition of declaration scrap `module declarations`"
        }));
    }

    #[test]
    fn rejects_expression_position_scrap_references() {
        let error = parse_source(
            "func main() -> Int32\n\
             {\n\
                 return <<value>>\n\
             }\n",
        )
        .unwrap_err();
        let diagnostic = error.diagnostic();

        assert_eq!(diagnostic.message(), "expected an expression");
        assert_eq!(
            diagnostic.primary().message(),
            "this token cannot start an expression"
        );
    }

    #[test]
    fn contextual_let_can_name_a_simple_binding() {
        let module = parse_source("func main() { let let = 0\n}\n").unwrap();
        let DeclarationSyntax::Function(function) = &module.declarations()[0] else {
            panic!("module declaration should be a function");
        };
        let StatementSyntax::Binding(binding) = &function.body().statements()[0] else {
            panic!("function body statement should be a binding");
        };
        let SimpleBindingPatternAtomSyntax::Identifier(identifier) = binding.pattern().atom()
        else {
            panic!("binding pattern should retain its identifier");
        };

        assert_eq!(identifier.text(), "let");
    }

    #[test]
    fn rejects_non_empty_arrays_at_the_empty_literal_boundary() {
        let error = parse_source("func main() { let _ = [1]\n}\n").unwrap_err();
        let diagnostic = error.diagnostic();

        assert_eq!(diagnostic.message(), "expected an empty array literal");
        assert_eq!(
            diagnostic.primary().message(),
            "the prototype currently supports only `[]`; non-empty array and dictionary literals are not implemented yet"
        );
    }

    #[test]
    fn rejects_top_level_statements() {
        let error = parse_source("return 0\n").unwrap_err();
        let diagnostic = error.diagnostic();

        assert_eq!(diagnostic.message(), "expected a declaration");
        assert_eq!(
            diagnostic.primary().message(),
            "this token cannot start a declaration"
        );
        assert_eq!(diagnostic.notes().len(), 1);
        assert_eq!(
            diagnostic.notes()[0].message(),
            "while parsing a module chunk"
        );
    }

    #[test]
    fn parse_error_exposes_its_diagnostic_as_a_borrowed_singleton_slice() {
        let error = parse_source("return 0\n").unwrap_err();
        let diagnostics = error.diagnostics();

        assert_eq!(diagnostics.len(), 1);
        assert!(std::ptr::eq(&diagnostics[0], error.diagnostic()));
    }

    #[test]
    fn parses_simple_function_parameters() {
        let module = parse_source(
            "func add(left: Int32, right: Int32) -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        )
        .unwrap();

        let DeclarationSyntax::Function(function) = &module.declarations()[0] else {
            panic!("module declaration should be a function");
        };

        let parameters = function.parameters();

        assert_eq!(parameters.parameters().len(), 2);
        assert_eq!(parameters.comma_tokens().len(), 1);
        assert_eq!(parameters.comma_tokens()[0].text(), ",");

        let left = &parameters.parameters()[0];
        let right = &parameters.parameters()[1];

        assert_eq!(left.name().text(), "left");
        assert_eq!(left.colon().unwrap().text(), ":");
        let Some(ExpressionSyntax::Identifier(left_type)) = left.type_expression() else {
            panic!("the left parameter type should be an identifier expression");
        };
        assert_eq!(left_type.name().text(), "Int32");
        assert_eq!(right.name().text(), "right");
        assert_eq!(right.colon().unwrap().text(), ":");
        let Some(ExpressionSyntax::Identifier(right_type)) = right.type_expression() else {
            panic!("the right parameter type should be an identifier expression");
        };
        assert_eq!(right_type.name().text(), "Int32");
    }

    #[test]
    fn empty_module_chunk_span_uses_the_empty_range_position() {
        let (source_manager, source_id) = source_file("func main() {}\n");
        let source = source_manager.source(source_id).unwrap();
        let lexed = lex_code_block(source, whole_file_span(source)).unwrap();
        let module = parse_module_chunk(&lexed, TokenRange::new(1, 1)).unwrap();
        let expected_position = lexed.tokens()[1].raw_token().span().start();

        assert!(module.declarations().is_empty());
        assert_eq!(module.span().start(), expected_position);
        assert_eq!(module.span().end(), expected_position);
    }

    fn parse_source(text: &str) -> Result<ModuleSyntax, ParseError> {
        let (source_manager, source_id) = source_file(text);
        let source = source_manager.source(source_id).unwrap();
        let lexed = lex_code_block(source, whole_file_span(source)).unwrap();
        let chunks = chunk_code_block(&lexed);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or_else(|| TokenRange::new(0, 0));

        parse_module_chunk(&lexed, module_chunk)
    }

    fn parse_first_module_chunk(lexed_code_block: &LexedCodeBlock) -> ModuleSyntax {
        let chunks = chunk_code_block(lexed_code_block);
        let module_chunk = chunks
            .module_chunk()
            .expect("fixture should have a module chunk");

        parse_module_chunk(lexed_code_block, module_chunk).unwrap()
    }

    fn first_statement_scrap_reference(module: &ModuleSyntax) -> &ScrapReferenceStatementSyntax {
        let DeclarationSyntax::Function(function) = &module.declarations()[0] else {
            panic!("first declaration should be a function");
        };
        let StatementSyntax::ScrapReference(reference) = &function.body().statements()[0] else {
            panic!("first statement should be a scrap reference");
        };

        reference
    }

    fn first_declaration_scrap_reference(module: &ModuleSyntax) -> &ScrapReferenceSyntax {
        let DeclarationSyntax::ScrapReference(reference) = &module.declarations()[0] else {
            panic!("first declaration should be a scrap reference");
        };

        reference
    }

    fn first_function_name(module: &ModuleSyntax) -> &str {
        let DeclarationSyntax::Function(function) = &module.declarations()[0] else {
            panic!("first declaration should be a function");
        };

        function.name().text()
    }

    fn lex_sources(texts: &[&str]) -> Vec<LexedCodeBlock> {
        texts.iter().map(|text| lex_source(text)).collect()
    }

    fn resolve_lexed_code_blocks(
        lexed_code_blocks: &[LexedCodeBlock],
    ) -> Result<ResolvedScrapGraph, lace_literate::ScrapResolutionError> {
        let chunked_code_blocks = lexed_code_blocks
            .iter()
            .map(chunk_code_block)
            .collect::<Vec<_>>();
        let document_code_blocks = lexed_code_blocks
            .iter()
            .zip(chunked_code_blocks.iter())
            .map(|(lexed_code_block, chunks)| DocumentCodeBlock::new(lexed_code_block, chunks))
            .collect::<Vec<_>>();

        resolve_scraps_in_document(document_code_blocks)
    }

    fn lex_source(text: &str) -> LexedCodeBlock {
        let (source_manager, source_id) = source_file(text);
        let source = source_manager.source(source_id).unwrap();

        lex_code_block(source, whole_file_span(source)).unwrap()
    }

    fn source_file(text: &str) -> (SourceManager, SourceID) {
        let mut source_manager = SourceManager::new();
        let source_id = source_manager.add_source("test.lace", text);

        (source_manager, source_id)
    }

    fn whole_file_span(source: &SourceFile) -> Span {
        source
            .span(BytePosition::new(0), source.text().end_position())
            .unwrap()
    }
}
