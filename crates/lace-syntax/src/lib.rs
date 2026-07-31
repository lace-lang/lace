//! Source-faithful concrete syntax and parsing for Lace code chunks.
//!
//! Lace syntax must preserve exact tokens and spans for diagnostics while
//! deferring semantic questions such as name meaning, operator association, and
//! whether an expression denotes a type. This crate owns the concrete syntax
//! tree (CST) and the parser that constructs it from a [`LexedCodeBlock`]. Words
//! remain lexer-level identifiers; parser context selects declaration,
//! statement, literal, and other language-specific meanings.
//!
//! # Ownership and invariants
//!
//! Syntax-node fields are private and have no public builders. The private
//! parser is therefore the invariant owner for delimiter pairing, child order,
//! list punctuation, node spans, and shape-specific guarantees. [`SyntaxToken`]
//! copies the lexical kind, spelling, and source span needed after parsing.
//! [`SyntaxTokenOrigin`] additionally identifies an exact fragment when
//! contextual angle syntax splits a maximal-munch operator token.
//!
//! Every [`TokenRange`] accepted by a parse entry point is local to the supplied
//! lexed block. Resolved-scrap entry points require a graph and lexed-block slice
//! that share the same document-local block ordering. These relationships are
//! documented constructor disciplines rather than identities encoded in the
//! handle types; the driver currently establishes them when assembling each
//! input. Parser entry points validate range bounds but cannot prove cross-value
//! provenance.
//!
//! # Construction and dependency direction
//!
//! `parse_module_chunk`, `parse_statement_sequence`, and
//! `parse_struct_body_element_sequence` select a grammar for one token range.
//! The resolved-scrap entry points use the same parsers for definition ranges,
//! preserving the reference and definition provenance rather than expanding
//! tokens. `SyntaxRegistry` selects contextual declaration and statement heads
//! shared by more than one declaration context. Module-only imports, foreign
//! functions, and compiler-bound kernel and target-facility declaration claims
//! are selected at the module root instead. The recursive-descent parser then
//! constructs postfix expressions, preserves the contextual `Array [N] T`
//! semi-keyword form as its own source-faithful expression, preserves symbolic
//! infix sequences for semantic association, and performs bounded probing where
//! generic angle delimiters overlap operator syntax. Parameter and call nodes
//! retain each explicit non-default passing-mode marker independently from the
//! type or value expression to which later semantic checking applies it.
//!
//! This crate depends only on earlier source, lexical, literate, and diagnostic
//! layers. The driver is the construction client and `lace-sema` is the primary
//! production consumer of CST. Re-exporting [`OperatorFixity`] lets semantic
//! clients share the exact lexical classification vocabulary without depending
//! directly on the lexer. Co-locating CST definitions and their sole constructor
//! protects the private representation; the file's size alone does not justify
//! a crate split. Postfix subscript access retains a general argument list in
//! this syntax layer. Semantic checking, rather than parsing, imposes the
//! one-index contract of the first fixed `Array` subset.
//!
//! # Reading order
//!
//! Begin with [`SyntaxToken`] and the root [`ModuleSyntax`],
//! [`DeclarationSyntax`], [`StatementSyntax`], and [`ExpressionSyntax`] enums.
//! Sample their concrete child records before moving to [`ParseError`] and the
//! public parse entry points. Then read `SyntaxRegistry`, `Parser` and its root
//! declaration/statement methods, the expression-precedence methods, generic
//! probing, and finally the token-cursor and diagnostic helpers.

use std::collections::HashMap;
use std::error::Error;
use std::fmt;

use lace_diagnostics::{Diagnostic, Label, Severity};
pub use lace_lex::OperatorFixity;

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

/// A declaration syntax node.
///
/// Most cases appear in every declaration context. Whole-module imports,
/// foreign functions, and compiler-bound kernel, Core-role, and target-facility
/// declarations have narrower placement rules enforced by the parser entry
/// point that admits them.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclarationSyntax {
    /// An `alias` declaration.
    Alias(Box<AliasDeclarationSyntax>),
    /// A nominal closed-sum declaration.
    ///
    Enum(Box<EnumDeclarationSyntax>),
    /// A `func` declaration.
    Function(Box<FunctionDeclarationSyntax>),
    /// A module-scoped, bodyless function implemented outside Lace.
    Foreign(Box<ForeignFunctionDeclarationSyntax>),
    /// A whole-module `import ModuleName` declaration.
    Import(Box<ImportDeclarationSyntax>),
    /// An `interface` declaration.
    Interface(Box<InterfaceDeclarationSyntax>),
    /// An `implement` declaration.
    Implementation(Box<ImplementationDeclarationSyntax>),
    /// An infix operator-metadata declaration.
    Operator(Box<InfixOperatorDeclarationSyntax>),
    /// A named precedence-group declaration.
    PrecedenceGroup(Box<PrecedenceGroupDeclarationSyntax>),
    /// A nominal value-type declaration with stored fields.
    ///
    Struct(Box<StructDeclarationSyntax>),
    /// A compiler-bound declaration headed by `kernel(role)`.
    ///
    /// Parsing preserves this claim but does not authenticate the source that
    /// made it. Semantic analysis admits privileged meaning only for a separate
    /// compiler-owned input domain.
    ///
    Kernel(Box<KernelDeclarationSyntax>),
    /// A compiler-bound Core type claim headed by `core(role)`.
    ///
    /// The CST records the claim without authenticating either its role or its
    /// containing source. Only later environment-aware semantic checking may
    /// associate the declaration with compiler-owned Core behavior.
    ///
    CoreType(Box<CoreTypeDeclarationSyntax>),
    /// A compiler-bound Core operation claim headed by `core(role)`.
    ///
    /// The CST records a bodyless callable contract without granting it
    /// compiler behavior. Environment-aware semantic checking must authenticate
    /// both the exact Core component and the role-specific signature.
    ///
    CoreFunction(Box<CoreFunctionDeclarationSyntax>),
    /// A compiler-bound declaration headed by `target(role)`.
    ///
    /// The CST preserves a target-facility claim without interpreting its role
    /// or authenticating the source. Semantic analysis must reject or validate
    /// the claim from compiler-provided provenance and resolved target facts.
    ///
    TargetFacility(Box<TargetFacilityDeclarationSyntax>),
    /// A declaration-position literate scrap reference.
    ScrapReference(ScrapReferenceSyntax),
}

impl DeclarationSyntax {
    /// Returns the source span covered by this declaration.
    pub fn span(&self) -> Span {
        match self {
            DeclarationSyntax::Alias(alias) => alias.span(),
            DeclarationSyntax::Enum(enumeration) => enumeration.span(),
            DeclarationSyntax::Function(function) => function.span(),
            DeclarationSyntax::Foreign(foreign) => foreign.span(),
            DeclarationSyntax::Import(import) => import.span(),
            DeclarationSyntax::Interface(interface) => interface.span(),
            DeclarationSyntax::Implementation(implementation) => implementation.span(),
            DeclarationSyntax::Operator(operator) => operator.span(),
            DeclarationSyntax::PrecedenceGroup(precedence) => precedence.span(),
            DeclarationSyntax::Struct(structure) => structure.span(),
            DeclarationSyntax::Kernel(kernel) => kernel.span(),
            DeclarationSyntax::CoreType(core_type) => core_type.span(),
            DeclarationSyntax::CoreFunction(core_function) => core_function.span(),
            DeclarationSyntax::TargetFacility(target_facility) => target_facility.span(),
            DeclarationSyntax::ScrapReference(reference) => reference.span(),
        }
    }
}

// ## Closed Nominal Sums
//
// An enum body is a closed inventory of stable case occurrences, not a
// declaration scope. A case payload is an ordered sequence of typed
// construction slots. Its optional names are external labels only: payload
// declarations introduce neither internal bindings nor case-local scope.

/// Concrete syntax for one nominal enum declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumDeclarationSyntax {
    span: Span,
    enum_token: SyntaxToken,
    name: SyntaxToken,
    generic_parameters: Option<GenericParameterClauseSyntax>,
    body: EnumBodySyntax,
}

impl EnumDeclarationSyntax {
    /// Returns the complete source extent of this enum declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `enum` introducer.
    pub fn enum_token(&self) -> &SyntaxToken {
        &self.enum_token
    }

    /// Returns the declared nominal type name.
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the written generic telescope, when present.
    ///
    /// The initial execution milestone rejects this surface semantically;
    /// preserving it here keeps declaration syntax source-faithful and leaves
    /// generic enum meaning to its owning language milestone.
    pub fn generic_parameters(&self) -> Option<&GenericParameterClauseSyntax> {
        self.generic_parameters.as_ref()
    }

    /// Returns the closed source-ordered case inventory.
    pub fn body(&self) -> &EnumBodySyntax {
        &self.body
    }
}

/// A brace-delimited sequence of enum cases.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumBodySyntax {
    span: Span,
    left_brace: SyntaxToken,
    elements: Vec<EnumBodyElementSyntax>,
    right_brace: SyntaxToken,
}

impl EnumBodySyntax {
    /// Returns the extent from the opening through the closing brace.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening brace.
    pub fn left_brace(&self) -> &SyntaxToken {
        &self.left_brace
    }

    /// Returns direct cases and nested case-position scraps in source order.
    pub fn elements(&self) -> &[EnumBodyElementSyntax] {
        &self.elements
    }

    /// Returns the closing brace.
    pub fn right_brace(&self) -> &SyntaxToken {
        &self.right_brace
    }
}

/// A sequence parsed under enum-body grammar without enclosing braces.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumBodyElementSequenceSyntax {
    span: Span,
    elements: Vec<EnumBodyElementSyntax>,
}

impl EnumBodyElementSequenceSyntax {
    /// Returns the complete source extent of this element sequence.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns cases and nested references in source order.
    pub fn elements(&self) -> &[EnumBodyElementSyntax] {
        &self.elements
    }
}

/// One direct element of an enum body or enum-body scrap definition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EnumBodyElementSyntax {
    /// One case occurrence.
    Case(Box<EnumCaseDeclarationSyntax>),
    /// A literate scrap whose definitions contribute more cases.
    ScrapReference(ScrapReferenceSyntax),
}

impl EnumBodyElementSyntax {
    /// Returns the source span covered by this direct body element.
    pub fn span(&self) -> Span {
        match self {
            Self::Case(case) => case.span(),
            Self::ScrapReference(reference) => reference.span(),
        }
    }
}

/// One case occurrence in an enum body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCaseDeclarationSyntax {
    span: Span,
    case_token: SyntaxToken,
    name: SyntaxToken,
    payload: Option<EnumCasePayloadListSyntax>,
    terminator: BodylessFormTerminatorSyntax,
}

impl EnumCaseDeclarationSyntax {
    /// Returns the complete source extent of this case declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `case` introducer.
    pub fn case_token(&self) -> &SyntaxToken {
        &self.case_token
    }

    /// Returns the owner-local case name.
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the written payload clause, when the case has one.
    pub fn payload(&self) -> Option<&EnumCasePayloadListSyntax> {
        self.payload.as_ref()
    }

    /// Returns the explicit or implicit case terminator.
    pub fn terminator(&self) -> &BodylessFormTerminatorSyntax {
        &self.terminator
    }
}

/// A parenthesized ordered enum-case payload declaration.
///
/// Parentheses and commas remain source syntax. The semantic payload contract
/// is carried by the slot sequence: each slot is positional, and its optional
/// external label validates that exact construction position without enabling
/// argument reordering.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCasePayloadListSyntax {
    span: Span,
    left_parenthesis: SyntaxToken,
    slots: Vec<EnumCasePayloadSlotSyntax>,
    comma_tokens: Vec<SyntaxToken>,
    right_parenthesis: SyntaxToken,
}

impl EnumCasePayloadListSyntax {
    /// Returns the complete parenthesized payload extent.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening parenthesis.
    pub fn left_parenthesis(&self) -> &SyntaxToken {
        &self.left_parenthesis
    }

    /// Returns payload slots in declaration and construction order.
    pub fn slots(&self) -> &[EnumCasePayloadSlotSyntax] {
        &self.slots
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

/// One type-bearing slot in an enum case payload.
///
/// A label clause begins with either an identifier or `_`. The former is the
/// external construction label; the latter is source-faithful evidence for the
/// explicit unlabeled spelling and has the same semantic meaning as omitting
/// the label and colon. No form introduces an internal binding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCasePayloadSlotSyntax {
    span: Span,
    label_clause: Option<EnumCasePayloadLabelClauseSyntax>,
    type_expression: ExpressionSyntax,
}

impl EnumCasePayloadSlotSyntax {
    /// Returns the complete source extent of this payload slot.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the optional external-label or explicit-unlabeled clause.
    pub fn label_clause(&self) -> Option<&EnumCasePayloadLabelClauseSyntax> {
        self.label_clause.as_ref()
    }

    /// Returns the external construction label, excluding an explicit `_`.
    pub fn external_label(&self) -> Option<&SyntaxToken> {
        self.label_clause
            .as_ref()
            .and_then(EnumCasePayloadLabelClauseSyntax::external_label)
    }

    /// Returns the colon following an explicit label spelling.
    pub fn colon(&self) -> Option<&SyntaxToken> {
        self.label_clause
            .as_ref()
            .map(EnumCasePayloadLabelClauseSyntax::colon)
    }

    /// Returns the ordinary expression parsed as the slot's type.
    pub fn type_expression(&self) -> &ExpressionSyntax {
        &self.type_expression
    }
}

/// The two meaningful prefix forms for an enum payload type.
///
/// Keeping `_:` distinct from an external label prevents syntax consumers from
/// accidentally treating the wildcard as a source-facing name. Both variants
/// retain their colon and exact token provenance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EnumCasePayloadLabelClauseSyntax {
    /// A construction label such as `radius:` or `to:`.
    External(ExternalLabelClauseSyntax),
    /// An explicit opt-out spelling such as `_:`.
    ExplicitlyUnlabeled {
        span: Span,
        wildcard: SyntaxToken,
        colon: SyntaxToken,
    },
}

impl EnumCasePayloadLabelClauseSyntax {
    /// Returns the complete prefix extent, including the colon.
    pub fn span(&self) -> Span {
        match self {
            Self::External(clause) => clause.span(),
            Self::ExplicitlyUnlabeled { span, .. } => *span,
        }
    }

    /// Returns the external construction label, when this is the named form.
    pub fn external_label(&self) -> Option<&SyntaxToken> {
        match self {
            Self::External(clause) => Some(clause.label()),
            Self::ExplicitlyUnlabeled { .. } => None,
        }
    }

    /// Returns the `_` token, when the source explicitly requested no label.
    pub fn explicit_unlabeled_token(&self) -> Option<&SyntaxToken> {
        match self {
            Self::External(_) => None,
            Self::ExplicitlyUnlabeled { wildcard, .. } => Some(wildcard),
        }
    }

    /// Returns the colon retained by either prefix form.
    pub fn colon(&self) -> &SyntaxToken {
        match self {
            Self::External(clause) => clause.colon(),
            Self::ExplicitlyUnlabeled { colon, .. } => colon,
        }
    }
}

/// Concrete syntax for one bodyless foreign function declaration.
///
/// A foreign function combines two source claims with different purposes. The
/// [`ForeignLinkageClauseSyntax`] names the external calling convention and
/// symbol, while the shared [`FunctionSignatureSyntax`] states the Lace
/// callable contract, including its required `unsafe` effect. This CST records
/// those spellings without authenticating either claim or constructing ABI
/// meaning; semantic analysis owns every such judgment.
///
/// The explicit semicolon is part of this node rather than an optional
/// [`BodylessFormTerminatorSyntax`]. Its presence keeps a foreign declaration
/// distinct from an ordinary function definition and prevents a line break
/// from making implementation ownership ambiguous.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ForeignFunctionDeclarationSyntax {
    span: Span,
    linkage: ForeignLinkageClauseSyntax,
    signature: FunctionSignatureSyntax,
    terminator: SyntaxToken,
}

impl ForeignFunctionDeclarationSyntax {
    /// Returns the source extent from `foreign` through the required semicolon.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the complete source-exact foreign linkage clause.
    ///
    pub fn linkage(&self) -> &ForeignLinkageClauseSyntax {
        &self.linkage
    }

    /// Returns the unsafe callable signature implemented by the foreign symbol.
    ///
    pub fn signature(&self) -> &FunctionSignatureSyntax {
        &self.signature
    }

    /// Returns the explicit semicolon that completes the bodyless declaration.
    ///
    pub fn terminator(&self) -> &SyntaxToken {
        &self.terminator
    }
}

/// The source-exact `foreign(linkage, symbol: name)` clause.
///
/// Both operands remain [`SyntaxToken`] string literals. Parsing checks only
/// their closed, non-interpolated literal shape; it neither decodes escapes nor
/// recognizes a calling convention, validates symbol contents, or associates
/// either spelling with a target. Keeping every separator token lets
/// diagnostics and tooling recover the exact source claim before semantic
/// checking turns valid metadata into canonical evidence.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ForeignLinkageClauseSyntax {
    span: Span,
    foreign_token: SyntaxToken,
    left_parenthesis: SyntaxToken,
    calling_convention_literal: SyntaxToken,
    comma: SyntaxToken,
    symbol_label: SyntaxToken,
    colon: SyntaxToken,
    symbol_literal: SyntaxToken,
    right_parenthesis: SyntaxToken,
}

impl ForeignLinkageClauseSyntax {
    /// Returns the source extent of the complete linkage clause.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `foreign` introducer.
    ///
    pub fn foreign_token(&self) -> &SyntaxToken {
        &self.foreign_token
    }

    /// Returns the opening parenthesis before the linkage operand.
    ///
    pub fn left_parenthesis(&self) -> &SyntaxToken {
        &self.left_parenthesis
    }

    /// Returns the undecoded calling-convention string literal.
    ///
    pub fn calling_convention_literal(&self) -> &SyntaxToken {
        &self.calling_convention_literal
    }

    /// Returns the comma separating the two linkage operands.
    ///
    pub fn comma(&self) -> &SyntaxToken {
        &self.comma
    }

    /// Returns the contextual `symbol` label.
    ///
    pub fn symbol_label(&self) -> &SyntaxToken {
        &self.symbol_label
    }

    /// Returns the colon following the `symbol` label.
    ///
    pub fn colon(&self) -> &SyntaxToken {
        &self.colon
    }

    /// Returns the undecoded external-symbol string literal.
    ///
    pub fn symbol_literal(&self) -> &SyntaxToken {
        &self.symbol_literal
    }

    /// Returns the closing parenthesis after the symbol operand.
    ///
    pub fn right_parenthesis(&self) -> &SyntaxToken {
        &self.right_parenthesis
    }
}

/// Concrete syntax for one whole-module import declaration.
///
/// The module name is one source-exact identifier rather than a path or an
/// expression. Syntax does not decide whether that spelling names an available
/// module; environment-aware semantic resolution owns that judgment and the
/// resulting module identity.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImportDeclarationSyntax {
    span: Span,
    import_token: SyntaxToken,
    module_name: SyntaxToken,
    terminator: BodylessFormTerminatorSyntax,
}

impl ImportDeclarationSyntax {
    /// Returns the complete source extent of the import declaration.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `import` introducer.
    ///
    pub fn import_token(&self) -> &SyntaxToken {
        &self.import_token
    }

    /// Returns the identifier-shaped top-level module name.
    ///
    pub fn module_name(&self) -> &SyntaxToken {
        &self.module_name
    }

    /// Returns the explicit or implicit declaration terminator.
    ///
    pub fn terminator(&self) -> &BodylessFormTerminatorSyntax {
        &self.terminator
    }
}

/// Concrete syntax for one compiler-bound `kernel(role)` declaration form.
///
/// This syntax is deliberately a source claim rather than proof of authority.
/// Keeping the prefix separate from the declared kind lets later compiler-owned
/// loading bind a role by exact syntax identity, while ordinary semantic inputs
/// can reject the same complete node at its `kernel` marker.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KernelDeclarationSyntax {
    span: Span,
    prefix: KernelDeclarationPrefixSyntax,
    kind: KernelDeclarationKindSyntax,
}

impl KernelDeclarationSyntax {
    /// Returns the source extent from `kernel` through the required semicolon.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source-exact prefix that names the claimed compiler role.
    ///
    pub fn prefix(&self) -> &KernelDeclarationPrefixSyntax {
        &self.prefix
    }

    /// Returns the compiler-bound declaration kind and its complete syntax.
    pub fn kind(&self) -> &KernelDeclarationKindSyntax {
        &self.kind
    }
}

/// The `kernel(role)` prefix shared by compiler-bound declaration forms.
///
/// The role remains an identifier-shaped source token. The parser neither maps
/// it to a compiler operation nor trusts a filename, spelling, or signature.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KernelDeclarationPrefixSyntax {
    span: Span,
    kernel_token: SyntaxToken,
    left_parenthesis: SyntaxToken,
    role: SyntaxToken,
    right_parenthesis: SyntaxToken,
}

impl KernelDeclarationPrefixSyntax {
    /// Returns the source extent from `kernel` through the closing parenthesis.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `kernel` introducer.
    ///
    pub fn kernel_token(&self) -> &SyntaxToken {
        &self.kernel_token
    }

    /// Returns the opening parenthesis before the role spelling.
    ///
    pub fn left_parenthesis(&self) -> &SyntaxToken {
        &self.left_parenthesis
    }

    /// Returns the identifier-shaped compiler-role spelling.
    ///
    pub fn role(&self) -> &SyntaxToken {
        &self.role
    }

    /// Returns the closing parenthesis after the role spelling.
    ///
    pub fn right_parenthesis(&self) -> &SyntaxToken {
        &self.right_parenthesis
    }
}

/// The declaration kind selected immediately after a `kernel(role)` prefix.
///
/// These cases are intentionally narrower than ordinary structs and functions:
/// a primitive binding has only a name, and a callable has a signature but no
/// Lace body. Both carry a required explicit semicolon in their concrete node.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum KernelDeclarationKindSyntax {
    /// A bodyless `type Name;` primitive-binding declaration.
    Type(Box<KernelTypeDeclarationSyntax>),
    /// A bodyless `func name(...) -> Result;` callable declaration.
    Function(Box<KernelFunctionDeclarationSyntax>),
}

impl KernelDeclarationKindSyntax {
    /// Returns the source extent from the kind introducer through its semicolon.
    ///
    pub fn span(&self) -> Span {
        match self {
            Self::Type(declaration) => declaration.span(),
            Self::Function(declaration) => declaration.span(),
        }
    }
}

/// Concrete syntax for a compiler-bound named primitive binding.
///
/// This form has no representation body. Its eventual primitive meaning comes
/// from trusted provenance and a validated role, never from the `type` or name
/// spellings retained here.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KernelTypeDeclarationSyntax {
    span: Span,
    type_token: SyntaxToken,
    name: SyntaxToken,
    terminator: SyntaxToken,
}

impl KernelTypeDeclarationSyntax {
    /// Returns the source extent from `type` through the required semicolon.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `type` declaration-kind token.
    ///
    pub fn type_token(&self) -> &SyntaxToken {
        &self.type_token
    }

    /// Returns the declared primitive-binding name.
    ///
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the required explicit semicolon.
    ///
    pub fn terminator(&self) -> &SyntaxToken {
        &self.terminator
    }
}

/// Concrete syntax for a compiler-bound bodyless callable declaration.
///
/// A distinct node prevents this declaration from being mistaken for either an
/// ordinary function definition, an interface requirement, or a foreign
/// callable. Those constructs have different authority and implementation
/// contracts even when their signatures resemble one another.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KernelFunctionDeclarationSyntax {
    span: Span,
    signature: KernelFunctionSignatureSyntax,
    terminator: SyntaxToken,
}

impl KernelFunctionDeclarationSyntax {
    /// Returns the source extent from `func` through the required semicolon.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the complete nongeneric callable signature.
    ///
    pub fn signature(&self) -> &KernelFunctionSignatureSyntax {
        &self.signature
    }

    /// Returns the required explicit semicolon.
    ///
    pub fn terminator(&self) -> &SyntaxToken {
        &self.terminator
    }
}

/// The required signature of a compiler-bound kernel callable.
///
/// Unlike an ordinary [`FunctionSignatureSyntax`], this form always has a
/// result clause and cannot carry fixity, generic parameters, constraints, or a
/// body. Parameter and result expressions still use the shared ordinary CST so
/// source fidelity does not create a second type-expression grammar.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KernelFunctionSignatureSyntax {
    span: Span,
    func_token: SyntaxToken,
    name: SyntaxToken,
    parameters: ParameterListSyntax,
    return_type: ReturnTypeClauseSyntax,
}

impl KernelFunctionSignatureSyntax {
    /// Returns the source extent from `func` through the result type expression.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `func` declaration-kind token.
    ///
    pub fn func_token(&self) -> &SyntaxToken {
        &self.func_token
    }

    /// Returns the declared callable name.
    ///
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the source-exact parameter list.
    ///
    pub fn parameters(&self) -> &ParameterListSyntax {
        &self.parameters
    }

    /// Returns the required result-type clause.
    ///
    pub fn return_type(&self) -> &ReturnTypeClauseSyntax {
        &self.return_type
    }
}

// ## Compiler-Known Core Facilities
//
// Core source remains ordinary, inspectable Lace source even when a declaration
// needs compiler-known meaning which ordinary source cannot express. The
// `core(role)` prefix supports two deliberately bodyless shapes: a type claim
// introduces no fields or constructors, while a function claim introduces no
// Lace body or external symbol. Neither shape grants authority by itself.
// Syntax preserves the source claim; semantic checking must pair its exact
// identity with trusted Core-module provenance before the role has any effect.

/// Concrete syntax for one compiler-bound Core type-role claim.
///
/// This node is the type-shaped branch selected after the shared `core(role)`
/// prefix. Keeping it distinct from [`CoreFunctionDeclarationSyntax`] lets
/// callers consume the exact type binder and terminator without a second
/// declaration-kind sum inside the node.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoreTypeDeclarationSyntax {
    span: Span,
    prefix: CoreDeclarationPrefixSyntax,
    type_claim: CoreTypeClaimSyntax,
}

impl CoreTypeDeclarationSyntax {
    /// Returns the source extent from `core` through the required semicolon.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source-exact prefix naming the claimed Core role.
    ///
    pub fn prefix(&self) -> &CoreDeclarationPrefixSyntax {
        &self.prefix
    }

    /// Returns the complete bodyless type claim following the prefix.
    ///
    pub fn type_claim(&self) -> &CoreTypeClaimSyntax {
        &self.type_claim
    }
}

/// The `core(role)` prefix shared by compiler-bound Core declarations.
///
/// The role is retained as an identifier-shaped token. Parsing neither maps
/// the spelling to a compiler role nor checks that the declaration came from
/// the exact compiler-contributed Core component. This separation is what
/// keeps copied `core(...)` source from becoming self-authenticating.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoreDeclarationPrefixSyntax {
    span: Span,
    core_token: SyntaxToken,
    left_parenthesis: SyntaxToken,
    role: SyntaxToken,
    right_parenthesis: SyntaxToken,
}

impl CoreDeclarationPrefixSyntax {
    /// Returns the source extent from `core` through the closing parenthesis.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `core` introducer.
    ///
    pub fn core_token(&self) -> &SyntaxToken {
        &self.core_token
    }

    /// Returns the opening parenthesis before the role spelling.
    ///
    pub fn left_parenthesis(&self) -> &SyntaxToken {
        &self.left_parenthesis
    }

    /// Returns the identifier-shaped Core-role spelling.
    ///
    pub fn role(&self) -> &SyntaxToken {
        &self.role
    }

    /// Returns the closing parenthesis after the role spelling.
    ///
    pub fn right_parenthesis(&self) -> &SyntaxToken {
        &self.right_parenthesis
    }
}

/// Concrete syntax for a bodyless compiler-bound Core operation claim.
///
/// A Core operation remains an ordinary callable after authentication, but its
/// implementation is supplied by compiler lowering rather than a Lace body or
/// a native symbol. The nongeneric written signature is preserved exactly so
/// later authentication can compare canonical types, labels, modes, and
/// effects against the closed role contract.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoreFunctionDeclarationSyntax {
    span: Span,
    prefix: CoreDeclarationPrefixSyntax,
    signature: CoreFunctionSignatureSyntax,
    terminator: SyntaxToken,
}

impl CoreFunctionDeclarationSyntax {
    /// Returns the source extent from `core` through the required semicolon.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source-exact prefix naming the claimed Core role.
    ///
    pub fn prefix(&self) -> &CoreDeclarationPrefixSyntax {
        &self.prefix
    }

    /// Returns the complete nongeneric Core-operation signature.
    ///
    pub fn signature(&self) -> &CoreFunctionSignatureSyntax {
        &self.signature
    }

    /// Returns the required explicit semicolon.
    ///
    pub fn terminator(&self) -> &SyntaxToken {
        &self.terminator
    }
}

/// The required signature of a compiler-bound Core operation.
///
/// Parameters and the result use ordinary expression CST. Semantic
/// authentication may recognize narrowly scoped component-only terms while
/// preserving the ordinary grammar and source spans used by diagnostics.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoreFunctionSignatureSyntax {
    span: Span,
    func_token: SyntaxToken,
    name: SyntaxToken,
    parameters: ParameterListSyntax,
    return_type: ReturnTypeClauseSyntax,
}

impl CoreFunctionSignatureSyntax {
    /// Returns the source extent from `func` through the result expression.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `func` declaration-kind token.
    ///
    pub fn func_token(&self) -> &SyntaxToken {
        &self.func_token
    }

    /// Returns the declared Core-operation name.
    ///
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the source-exact parameter list.
    ///
    pub fn parameters(&self) -> &ParameterListSyntax {
        &self.parameters
    }

    /// Returns the required result-type clause.
    ///
    pub fn return_type(&self) -> &ReturnTypeClauseSyntax {
        &self.return_type
    }
}

/// Concrete syntax following a `core(role)` prefix.
///
/// The optional generic binder uses the ordinary generic-parameter CST. Syntax
/// preserves all written names and annotations but deliberately does not
/// validate a role-specific name, arity, or parameter classifier. The claim is
/// bodyless and explicitly terminated so it cannot accidentally imply ordinary
/// stored fields, source construction, or structural semantics.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoreTypeClaimSyntax {
    span: Span,
    type_token: SyntaxToken,
    name: SyntaxToken,
    generic_parameters: Option<GenericParameterClauseSyntax>,
    terminator: SyntaxToken,
}

impl CoreTypeClaimSyntax {
    /// Returns the source extent from `type` through the required semicolon.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `type` declaration-kind token.
    ///
    pub fn type_token(&self) -> &SyntaxToken {
        &self.type_token
    }

    /// Returns the declared Core type name.
    ///
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the written generic binder, when present.
    ///
    pub fn generic_parameters(&self) -> Option<&GenericParameterClauseSyntax> {
        self.generic_parameters.as_ref()
    }

    /// Returns the required explicit semicolon.
    ///
    pub fn terminator(&self) -> &SyntaxToken {
        &self.terminator
    }
}

/// Concrete syntax for one compiler-bound `target(role)` declaration form.
///
/// A **target facility declaration** describes a target-owned type or operation
/// in compiler-contributed environment source. This node is source evidence,
/// not authority: the role remains uninterpreted until semantic checking can
/// combine it with exact component provenance and resolved target facts.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TargetFacilityDeclarationSyntax {
    span: Span,
    prefix: TargetFacilityDeclarationPrefixSyntax,
    kind: TargetFacilityDeclarationKindSyntax,
}

impl TargetFacilityDeclarationSyntax {
    /// Returns the source extent from `target` through the required semicolon.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source-exact prefix that names the claimed target-facility role.
    ///
    pub fn prefix(&self) -> &TargetFacilityDeclarationPrefixSyntax {
        &self.prefix
    }

    /// Returns the target-facility declaration kind and its complete syntax.
    ///
    pub fn kind(&self) -> &TargetFacilityDeclarationKindSyntax {
        &self.kind
    }
}

/// The `target(role)` prefix shared by target-facility declaration forms.
///
/// The role remains an identifier-shaped source token. Syntax neither maps the
/// spelling to an ABI fact nor checks whether the containing source is the
/// compiler-contributed `C` or `POSIX` component.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TargetFacilityDeclarationPrefixSyntax {
    span: Span,
    target_token: SyntaxToken,
    left_parenthesis: SyntaxToken,
    role: SyntaxToken,
    right_parenthesis: SyntaxToken,
}

impl TargetFacilityDeclarationPrefixSyntax {
    /// Returns the source extent from `target` through the closing parenthesis.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `target` introducer.
    ///
    pub fn target_token(&self) -> &SyntaxToken {
        &self.target_token
    }

    /// Returns the opening parenthesis before the role spelling.
    ///
    pub fn left_parenthesis(&self) -> &SyntaxToken {
        &self.left_parenthesis
    }

    /// Returns the identifier-shaped target-facility role spelling.
    ///
    pub fn role(&self) -> &SyntaxToken {
        &self.role
    }

    /// Returns the closing parenthesis after the role spelling.
    ///
    pub fn right_parenthesis(&self) -> &SyntaxToken {
        &self.right_parenthesis
    }
}

/// The declaration kind selected after a `target(role)` prefix.
///
/// Target-owned scalar and pointer carriers use the type case. Target-provided
/// operations use the callable case. Both are bodyless and require an explicit
/// semicolon so the compiler-bound contract has one unambiguous source extent.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TargetFacilityDeclarationKindSyntax {
    /// A bodyless `type Name` declaration with an optional generic binder.
    Type(Box<TargetFacilityTypeDeclarationSyntax>),
    /// A bodyless `func name(...) -> Result` operation declaration.
    Function(Box<TargetFacilityFunctionDeclarationSyntax>),
}

impl TargetFacilityDeclarationKindSyntax {
    /// Returns the source extent from the kind introducer through its semicolon.
    ///
    pub fn span(&self) -> Span {
        match self {
            Self::Type(declaration) => declaration.span(),
            Self::Function(declaration) => declaration.span(),
        }
    }
}

/// Concrete syntax for a target-owned carrier or type-constructor claim.
///
/// Scalar carriers omit `generic_parameters`; a pointer constructor such as
/// `C.Ptr<T>` retains its binder. Syntax preserves whatever identifier-shaped
/// role and binder were written, while later authentication owns role-specific
/// name, arity, and annotation validation.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TargetFacilityTypeDeclarationSyntax {
    span: Span,
    type_token: SyntaxToken,
    name: SyntaxToken,
    generic_parameters: Option<GenericParameterClauseSyntax>,
    terminator: SyntaxToken,
}

impl TargetFacilityTypeDeclarationSyntax {
    /// Returns the source extent from `type` through the required semicolon.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `type` declaration-kind token.
    ///
    pub fn type_token(&self) -> &SyntaxToken {
        &self.type_token
    }

    /// Returns the declared target-facility type name.
    ///
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the written generic binder, when the type is a constructor.
    ///
    pub fn generic_parameters(&self) -> Option<&GenericParameterClauseSyntax> {
        self.generic_parameters.as_ref()
    }

    /// Returns the required explicit semicolon.
    ///
    pub fn terminator(&self) -> &SyntaxToken {
        &self.terminator
    }
}

/// Concrete syntax for a bodyless target-provided operation claim.
///
/// A target operation is distinct from both a kernel intrinsic and a foreign
/// function. The former is irreducible language machinery; the latter names an
/// external implementation. Authentication and lowering give the operation its
/// eventual semantic identity without changing this source-faithful shape.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TargetFacilityFunctionDeclarationSyntax {
    span: Span,
    signature: TargetFacilityFunctionSignatureSyntax,
    terminator: SyntaxToken,
}

impl TargetFacilityFunctionDeclarationSyntax {
    /// Returns the source extent from `func` through the required semicolon.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the complete target-operation signature.
    ///
    pub fn signature(&self) -> &TargetFacilityFunctionSignatureSyntax {
        &self.signature
    }

    /// Returns the required explicit semicolon.
    ///
    pub fn terminator(&self) -> &SyntaxToken {
        &self.terminator
    }
}

/// The required signature of a compiler-bound target operation.
///
/// A target operation may carry a generic binder when its authenticated role
/// defines one. Parameter and result terms use ordinary expression CST so
/// target-facility syntax does not invent a second type-expression language.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TargetFacilityFunctionSignatureSyntax {
    span: Span,
    func_token: SyntaxToken,
    name: SyntaxToken,
    generic_parameters: Option<GenericParameterClauseSyntax>,
    parameters: ParameterListSyntax,
    return_type: ReturnTypeClauseSyntax,
}

impl TargetFacilityFunctionSignatureSyntax {
    /// Returns the source extent from `func` through the result type expression.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `func` declaration-kind token.
    ///
    pub fn func_token(&self) -> &SyntaxToken {
        &self.func_token
    }

    /// Returns the declared target-operation name.
    ///
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the written generic binder, when the authenticated role has one.
    ///
    pub fn generic_parameters(&self) -> Option<&GenericParameterClauseSyntax> {
        self.generic_parameters.as_ref()
    }

    /// Returns the source-exact parameter list.
    ///
    pub fn parameters(&self) -> &ParameterListSyntax {
        &self.parameters
    }

    /// Returns the required result-type clause.
    ///
    pub fn return_type(&self) -> &ReturnTypeClauseSyntax {
        &self.return_type
    }
}

/// Concrete syntax for one nominal struct declaration.
///
/// A written generic parameter clause belongs to the nominal declaration
/// rather than its field body. Keeping that telescope explicit here lets
/// semantic indexing give the source struct one generic wrapper and one inner
/// type-denoting layer without re-parsing header expressions. The dedicated
/// body remains distinct from a declaration block so fields cannot
/// accidentally acquire module or implementation-member semantics.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructDeclarationSyntax {
    span: Span,
    struct_token: SyntaxToken,
    name: SyntaxToken,
    generic_parameters: Option<GenericParameterClauseSyntax>,
    body: StructBodySyntax,
}

impl StructDeclarationSyntax {
    /// Returns the complete source extent of the struct declaration.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `struct` introducer.
    ///
    pub fn struct_token(&self) -> &SyntaxToken {
        &self.struct_token
    }

    /// Returns the declared nominal type name.
    ///
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the written generic telescope, when this struct is generic.
    ///
    pub fn generic_parameters(&self) -> Option<&GenericParameterClauseSyntax> {
        self.generic_parameters.as_ref()
    }

    /// Returns the brace-delimited stored-field body.
    ///
    pub fn body(&self) -> &StructBodySyntax {
        &self.body
    }
}

/// A brace-delimited sequence of stored fields and field-position scraps.
///
/// This node is intentionally not a [`DeclarationBlockSyntax`]. Struct fields
/// occupy one ordered owner-qualified namespace, and a scrap reference in this
/// body contributes more elements to that same sequence rather than creating
/// declarations in a nested lexical scope.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructBodySyntax {
    span: Span,
    left_brace: SyntaxToken,
    elements: Vec<StructBodyElementSyntax>,
    right_brace: SyntaxToken,
}

impl StructBodySyntax {
    /// Returns the source extent from the opening through the closing brace.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening brace token.
    ///
    pub fn left_brace(&self) -> &SyntaxToken {
        &self.left_brace
    }

    /// Returns direct body elements in source order.
    ///
    pub fn elements(&self) -> &[StructBodyElementSyntax] {
        &self.elements
    }

    /// Returns the closing brace token.
    ///
    pub fn right_brace(&self) -> &SyntaxToken {
        &self.right_brace
    }
}

/// A sequence parsed under struct-body grammar without enclosing braces.
///
/// Literate scrap definitions use this shape because the reference site owns
/// the surrounding struct body. The sequence may itself contain nested scrap
/// references, which remain ordered alongside direct stored fields.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructBodyElementSequenceSyntax {
    span: Span,
    elements: Vec<StructBodyElementSyntax>,
}

impl StructBodyElementSequenceSyntax {
    /// Returns the complete source extent of this element sequence.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns stored fields and nested references in source order.
    ///
    pub fn elements(&self) -> &[StructBodyElementSyntax] {
        &self.elements
    }
}

/// One direct element of a struct body or struct-body scrap definition.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StructBodyElementSyntax {
    /// An explicitly typed immutable or mutable stored field.
    ///
    StoredField(Box<StoredFieldDeclarationSyntax>),
    /// A literate scrap reference whose definitions contribute more elements.
    ///
    ScrapReference(ScrapReferenceSyntax),
}

impl StructBodyElementSyntax {
    /// Returns the source span covered by this direct body element.
    ///
    pub fn span(&self) -> Span {
        match self {
            Self::StoredField(field) => field.span(),
            Self::ScrapReference(reference) => reference.span(),
        }
    }
}

/// Source-exact mutability introducer for one stored field.
///
/// Stored fields use their own introducer type instead of the local-binding
/// node because fields require an annotation, forbid an initializer, and do
/// not introduce a sequential lexical binding.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StoredFieldIntroducerSyntax {
    /// The `let` introducer for an immutable stored field.
    ///
    Let(SyntaxToken),
    /// The `var` introducer for a mutable stored field.
    ///
    Var(SyntaxToken),
}

impl StoredFieldIntroducerSyntax {
    /// Returns the contextual token claimed by stored-field grammar.
    ///
    pub fn token(&self) -> &SyntaxToken {
        match self {
            Self::Let(token) | Self::Var(token) => token,
        }
    }

    /// Returns the source extent of the introducer token.
    ///
    pub fn span(&self) -> Span {
        self.token().span()
    }
}

/// Concrete syntax for one explicitly typed stored field.
///
/// Semantic checking later decides whether the ordinary annotation expression
/// denotes a data type. The CST records only the required spelling and its
/// immutable-versus-mutable field distinction.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StoredFieldDeclarationSyntax {
    span: Span,
    introducer: StoredFieldIntroducerSyntax,
    name: SyntaxToken,
    annotation: ColonAnnotationSyntax,
    terminator: BodylessFormTerminatorSyntax,
}

impl StoredFieldDeclarationSyntax {
    /// Returns the complete source extent of this stored-field declaration.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source-exact field mutability and introducer token.
    ///
    pub fn introducer(&self) -> &StoredFieldIntroducerSyntax {
        &self.introducer
    }

    /// Returns the stored field's owner-local source name.
    ///
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the required ordinary-expression type annotation.
    ///
    pub fn annotation(&self) -> &ColonAnnotationSyntax {
        &self.annotation
    }

    /// Returns the explicit or implicit field terminator.
    ///
    pub fn terminator(&self) -> &BodylessFormTerminatorSyntax {
        &self.terminator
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
    terminator: BodylessFormTerminatorSyntax,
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
    pub fn terminator(&self) -> &BodylessFormTerminatorSyntax {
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

/// Concrete syntax for an external argument label followed by its colon.
///
/// Label position has its own word namespace: every identifier-shaped spelling
/// is preserved here without being interpreted as a literal, keyword, or word
/// operator. Declaration parameters use a different two-name spelling and
/// therefore store their optional label token directly on [`ParameterSyntax`].
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExternalLabelClauseSyntax {
    span: Span,
    label: SyntaxToken,
    colon: SyntaxToken,
}

impl ExternalLabelClauseSyntax {
    /// Returns the source span from the label through the colon.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the identifier-shaped external label token.
    ///
    pub fn label(&self) -> &SyntaxToken {
        &self.label
    }

    /// Returns the colon separating the label from its argument or type.
    ///
    pub fn colon(&self) -> &SyntaxToken {
        &self.colon
    }
}

/// Syntax shared by declarations and clauses that end without an enclosed body.
///
/// Imports, aliases, operator metadata, precedence clauses, and interface
/// requirements all preserve the same source-exact distinction between a
/// written semicolon and an implicit grammar boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BodylessFormTerminatorSyntax {
    /// An explicit semicolon token.
    Semicolon(SyntaxToken),
    /// An implicit terminator at a line break, closing brace, or end of input.
    Implicit,
}

impl BodylessFormTerminatorSyntax {
    /// Returns the explicit semicolon token, if present.
    pub fn semicolon(&self) -> Option<&SyntaxToken> {
        match self {
            BodylessFormTerminatorSyntax::Semicolon(token) => Some(token),
            BodylessFormTerminatorSyntax::Implicit => None,
        }
    }
}

/// Concrete syntax for an infix operator-metadata declaration.
///
/// This declaration gives a symbolic spelling its infix identity and names the
/// precedence group that will govern association. It does not implement the
/// operation; a [`FunctionDeclarationSyntax`] with a matching symbolic name
/// remains an ordinary callable declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InfixOperatorDeclarationSyntax {
    span: Span,
    infix_token: SyntaxToken,
    operator_token: SyntaxToken,
    symbol: SyntaxToken,
    colon: SyntaxToken,
    precedence_group_name: SyntaxToken,
    terminator: BodylessFormTerminatorSyntax,
}

impl InfixOperatorDeclarationSyntax {
    /// Returns the source span covered by the complete declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `infix` fixity modifier.
    pub fn infix_token(&self) -> &SyntaxToken {
        &self.infix_token
    }

    /// Returns the contextual `operator` introducer.
    pub fn operator_token(&self) -> &SyntaxToken {
        &self.operator_token
    }

    /// Returns the exact symbolic spelling being declared.
    pub fn symbol(&self) -> &SyntaxToken {
        &self.symbol
    }

    /// Returns the colon separating the symbol from its precedence group.
    pub fn colon(&self) -> &SyntaxToken {
        &self.colon
    }

    /// Returns the written precedence-group name before semantic resolution.
    pub fn precedence_group_name(&self) -> &SyntaxToken {
        &self.precedence_group_name
    }

    /// Returns the written semicolon or implicit declaration boundary.
    pub fn terminator(&self) -> &BodylessFormTerminatorSyntax {
        &self.terminator
    }
}

/// Concrete syntax for one named precedence-group declaration.
///
/// Syntax retains the ordered clause body and every written token. Semantic
/// indexing later owns name resolution, duplicate detection, and graph
/// validation; none of those unordered meanings are inferred here.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrecedenceGroupDeclarationSyntax {
    span: Span,
    precedence_token: SyntaxToken,
    name: SyntaxToken,
    body: PrecedenceGroupBodySyntax,
}

impl PrecedenceGroupDeclarationSyntax {
    /// Returns the source span covered by the complete declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `precedence` introducer.
    pub fn precedence_token(&self) -> &SyntaxToken {
        &self.precedence_token
    }

    /// Returns the declared precedence-group name.
    pub fn name(&self) -> &SyntaxToken {
        &self.name
    }

    /// Returns the brace-delimited source-order clause body.
    pub fn body(&self) -> &PrecedenceGroupBodySyntax {
        &self.body
    }
}

/// Brace-delimited clauses of a precedence-group declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrecedenceGroupBodySyntax {
    span: Span,
    left_brace: SyntaxToken,
    clauses: Vec<PrecedenceGroupClauseSyntax>,
    right_brace: SyntaxToken,
}

impl PrecedenceGroupBodySyntax {
    /// Returns the source span from the opening through the closing brace.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening brace.
    pub fn left_brace(&self) -> &SyntaxToken {
        &self.left_brace
    }

    /// Returns the typed clauses in written order, including repetitions.
    pub fn clauses(&self) -> &[PrecedenceGroupClauseSyntax] {
        &self.clauses
    }

    /// Returns the closing brace.
    pub fn right_brace(&self) -> &SyntaxToken {
        &self.right_brace
    }
}

/// One grammatically classified precedence-group clause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PrecedenceGroupClauseSyntax {
    /// A `higher_than: ...` relation list.
    HigherThan(PrecedenceRelationClauseSyntax),
    /// A `lower_than: ...` relation list.
    LowerThan(PrecedenceRelationClauseSyntax),
    /// An `associativity: ...` clause.
    Associativity(PrecedenceAssociativityClauseSyntax),
}

impl PrecedenceGroupClauseSyntax {
    /// Returns the source span covered by this clause and its terminator.
    pub fn span(&self) -> Span {
        match self {
            Self::HigherThan(clause) | Self::LowerThan(clause) => clause.span(),
            Self::Associativity(clause) => clause.span(),
        }
    }
}

/// Concrete syntax for a precedence relation and its nonempty name list.
///
/// Repeated names and clauses are preserved deliberately. Whether those names
/// exist and which identity edges they contribute are semantic questions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrecedenceRelationClauseSyntax {
    span: Span,
    relation_token: SyntaxToken,
    colon: SyntaxToken,
    group_names: Vec<SyntaxToken>,
    comma_tokens: Vec<SyntaxToken>,
    terminator: BodylessFormTerminatorSyntax,
}

impl PrecedenceRelationClauseSyntax {
    /// Returns the source span covered by the clause and its terminator.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the written `higher_than` or `lower_than` token.
    pub fn relation_token(&self) -> &SyntaxToken {
        &self.relation_token
    }

    /// Returns the colon separating the relation from its names.
    pub fn colon(&self) -> &SyntaxToken {
        &self.colon
    }

    /// Returns the referenced group-name tokens in source order.
    pub fn group_names(&self) -> &[SyntaxToken] {
        &self.group_names
    }

    /// Returns the commas separating group names in source order.
    pub fn comma_tokens(&self) -> &[SyntaxToken] {
        &self.comma_tokens
    }

    /// Returns the written semicolon or implicit clause boundary.
    pub fn terminator(&self) -> &BodylessFormTerminatorSyntax {
        &self.terminator
    }
}

/// Concrete syntax for one associativity clause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrecedenceAssociativityClauseSyntax {
    span: Span,
    associativity_token: SyntaxToken,
    colon: SyntaxToken,
    value: PrecedenceAssociativitySyntax,
    terminator: BodylessFormTerminatorSyntax,
}

impl PrecedenceAssociativityClauseSyntax {
    /// Returns the source span covered by the clause and its terminator.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `associativity` clause name.
    pub fn associativity_token(&self) -> &SyntaxToken {
        &self.associativity_token
    }

    /// Returns the colon separating the clause name from its value.
    pub fn colon(&self) -> &SyntaxToken {
        &self.colon
    }

    /// Returns the grammatically classified associativity value.
    pub fn value(&self) -> &PrecedenceAssociativitySyntax {
        &self.value
    }

    /// Returns the written semicolon or implicit clause boundary.
    pub fn terminator(&self) -> &BodylessFormTerminatorSyntax {
        &self.terminator
    }
}

/// One of the three allowed precedence associativity values.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PrecedenceAssociativitySyntax {
    /// The contextual value `left`.
    Left(SyntaxToken),
    /// The contextual value `right`.
    Right(SyntaxToken),
    /// The contextual value `none`.
    None(SyntaxToken),
}

impl PrecedenceAssociativitySyntax {
    /// Returns the exact contextual value token.
    pub fn token(&self) -> &SyntaxToken {
        match self {
            Self::Left(token) | Self::Right(token) | Self::None(token) => token,
        }
    }
}

/// The callable signature shared by definitions, requirements, and foreign functions.
///
/// A signature deliberately stops before the construct-specific completion:
/// an ordinary declaration owns a statement body, while an interface
/// requirement owns a declaration terminator and a foreign function owns its
/// preceding linkage clause plus a required semicolon. Keeping those
/// completions in their distinct parent nodes prevents bodyless functions from
/// leaking into ordinary source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionSignatureSyntax {
    span: Span,
    unsafe_token: Option<SyntaxToken>,
    fixity_modifier: Option<SyntaxToken>,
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

    /// Returns the contextual `unsafe` effect modifier, if one was written.
    pub fn unsafe_token(&self) -> Option<&SyntaxToken> {
        self.unsafe_token.as_ref()
    }

    /// Returns the written symbolic-function fixity modifier, if any.
    ///
    /// The current executable declaration subset accepts only `infix`; using a
    /// fixity-neutral accessor keeps the shared signature representation ready
    /// for the reserved prefix and postfix forms without misnaming its meaning.
    pub fn fixity_modifier(&self) -> Option<&SyntaxToken> {
        self.fixity_modifier.as_ref()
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
    terminator: BodylessFormTerminatorSyntax,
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

    /// Returns the written semicolon or implicit requirement boundary.
    pub fn terminator(&self) -> &BodylessFormTerminatorSyntax {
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

    /// Returns declaration parameters in source order.
    ///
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

/// Concrete syntax for one declaration parameter.
///
/// The one-name form introduces an internal binding without an external label.
/// The two-name form stores its first word as the label and its second word as
/// the internal binding. Keeping the fields distinct prevents body lookup from
/// accidentally treating a source-facing label as a local name.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParameterSyntax {
    span: Span,
    external_label: Option<SyntaxToken>,
    internal_name: SyntaxToken,
    passing_mode: Option<PassingModeSyntax>,
    annotation: Option<ColonAnnotationSyntax>,
}

impl ParameterSyntax {
    /// Returns the source span covered by this parameter.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the external argument label, if the two-name form was written.
    ///
    pub fn external_label(&self) -> Option<&SyntaxToken> {
        self.external_label.as_ref()
    }

    /// Returns the internal parameter name introduced into the function body.
    ///
    pub fn internal_name(&self) -> &SyntaxToken {
        &self.internal_name
    }

    /// Returns the explicitly written non-default passing mode.
    ///
    /// Absence represents the default value mode; Lace provides no explicit
    /// source marker for that mode.
    ///
    pub fn passing_mode(&self) -> Option<&PassingModeSyntax> {
        self.passing_mode.as_ref()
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
        self.internal_name.text() == "this" && self.annotation.is_none()
    }
}

/// A source-written non-default parameter-passing mode.
///
/// The syntax representation preserves the exact keyword token rather than
/// reducing it to a semantic mode. This lets later checking distinguish source
/// provenance from the canonical mode that participates in callable identity.
/// Default value passing has no syntax node because Lace requires it to remain
/// implicit.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PassingModeSyntax {
    /// An exclusive read-write borrow introduced by `inout`.
    Inout(SyntaxToken),
}

impl PassingModeSyntax {
    /// Returns the source span of the passing-mode keyword.
    ///
    pub fn span(&self) -> Span {
        self.keyword().span()
    }

    /// Returns the exact contextual keyword that introduces this mode.
    ///
    pub fn keyword(&self) -> &SyntaxToken {
        match self {
            PassingModeSyntax::Inout(keyword) => keyword,
        }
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
///
/// Definition bodies use the broad module-declaration grammar because a scrap
/// reference node does not encode whether it appeared at module scope or in a
/// nested declaration block. Returning an import here preserves source syntax;
/// it does not establish that the reference site admits that import. The client
/// that expands declarations must validate site-specific placement while it
/// still has the enclosing declaration context.
///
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

/// Enum-body scraps parsed as ordered case-position sequences.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedEnumBodyScrapReference {
    reference_code_block_index: usize,
    reference: ScrapReferenceSyntax,
    definition_bodies: Vec<ParsedEnumBodyScrapDefinition>,
}

impl ParsedEnumBodyScrapReference {
    /// Returns the document-local code block containing the reference.
    pub fn reference_code_block_index(&self) -> usize {
        self.reference_code_block_index
    }

    /// Returns the preserved enum-body reference syntax.
    pub fn reference(&self) -> &ScrapReferenceSyntax {
        &self.reference
    }

    /// Returns definitions parsed under enum-body grammar.
    pub fn definition_bodies(&self) -> &[ParsedEnumBodyScrapDefinition] {
        &self.definition_bodies
    }
}

/// One scrap definition parsed as an enum-body element sequence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedEnumBodyScrapDefinition {
    code_block_index: usize,
    introduction_token_index: usize,
    introduction_span: Span,
    raw_name: String,
    body: EnumBodyElementSequenceSyntax,
}

impl ParsedEnumBodyScrapDefinition {
    /// Returns the document-local code block containing this definition.
    pub fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the definition introducer's token index.
    pub fn introduction_token_index(&self) -> usize {
        self.introduction_token_index
    }

    /// Returns the source span of the definition introduction.
    pub fn introduction_span(&self) -> Span {
        self.introduction_span
    }

    /// Returns the exact written scrap name.
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }

    /// Returns the ordered cases and nested references in this definition.
    pub fn body(&self) -> &EnumBodyElementSequenceSyntax {
        &self.body
    }
}

/// Struct-body scrap definitions parsed through their resolved reference.
///
/// The reference remains a direct element of its owning struct body. Matching
/// definitions are retained separately so later indexing can combine their
/// fields in resolver order without erasing definition provenance.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedStructBodyScrapReference {
    reference_code_block_index: usize,
    reference: ScrapReferenceSyntax,
    definition_bodies: Vec<ParsedStructBodyScrapDefinition>,
}

impl ParsedStructBodyScrapReference {
    /// Returns the document-local code-block index containing the reference.
    ///
    pub fn reference_code_block_index(&self) -> usize {
        self.reference_code_block_index
    }

    /// Returns the preserved struct-body reference syntax.
    ///
    pub fn reference(&self) -> &ScrapReferenceSyntax {
        &self.reference
    }

    /// Returns matching definitions parsed under struct-body grammar.
    ///
    pub fn definition_bodies(&self) -> &[ParsedStructBodyScrapDefinition] {
        &self.definition_bodies
    }
}

/// One scrap definition body parsed as a struct-body element sequence.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedStructBodyScrapDefinition {
    code_block_index: usize,
    introduction_token_index: usize,
    introduction_span: Span,
    raw_name: String,
    body: StructBodyElementSequenceSyntax,
}

impl ParsedStructBodyScrapDefinition {
    /// Returns the document-local code-block index containing this definition.
    ///
    pub fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the token index of the scrap definition introduction.
    ///
    pub fn introduction_token_index(&self) -> usize {
        self.introduction_token_index
    }

    /// Returns the source span of the scrap definition introduction.
    ///
    pub fn introduction_span(&self) -> Span {
        self.introduction_span
    }

    /// Returns the exact scrap name text between `<<` and `>>`.
    ///
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }

    /// Returns the definition parsed as ordered struct-body elements.
    ///
    pub fn body(&self) -> &StructBodyElementSequenceSyntax {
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
    /// A binding introduced by `let` or `var`.
    Binding(Box<BindingStatementSyntax>),
    /// A source destination and value separated by assignment punctuation.
    Assignment(Box<AssignmentStatementSyntax>),
    /// A statement-position `if` / `else if` / `else` chain.
    If(Box<IfStatementSyntax>),
    /// An exhaustive structural choice over one scrutinee.
    Match(Box<MatchStatementSyntax>),
    /// A condition-controlled `while` loop.
    While(Box<WhileStatementSyntax>),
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
            StatementSyntax::Assignment(statement) => statement.span(),
            StatementSyntax::If(statement) => statement.span(),
            StatementSyntax::Match(statement) => statement.span(),
            StatementSyntax::While(statement) => statement.span(),
            StatementSyntax::Return(statement) => statement.span(),
            StatementSyntax::ScrapReference(statement) => statement.span(),
        }
    }
}

// ## Narrow Structural Matching
//
// The initial match grammar deliberately separates pattern labels from arm
// bodies. Exact enum cases and wildcard/default are statically comparable,
// which lets semantic analysis compute one order-independent decision plan.
// Statement and expression forms share the same pattern vocabulary but retain
// distinct body shapes.

/// Concrete syntax for one statement-position match.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MatchStatementSyntax {
    span: Span,
    match_token: SyntaxToken,
    scrutinee: ExpressionSyntax,
    left_brace: SyntaxToken,
    arms: Vec<MatchArmSyntax>,
    right_brace: SyntaxToken,
}

impl MatchStatementSyntax {
    /// Returns the complete source extent of this match.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `match` introducer.
    pub fn match_token(&self) -> &SyntaxToken {
        &self.match_token
    }

    /// Returns the expression evaluated once before arm selection.
    pub fn scrutinee(&self) -> &ExpressionSyntax {
        &self.scrutinee
    }

    /// Returns the opening arm-list brace.
    pub fn left_brace(&self) -> &SyntaxToken {
        &self.left_brace
    }

    /// Returns source-written arms in presentation order.
    pub fn arms(&self) -> &[MatchArmSyntax] {
        &self.arms
    }

    /// Returns the closing arm-list brace.
    pub fn right_brace(&self) -> &SyntaxToken {
        &self.right_brace
    }
}

/// One pattern and statement sequence in a statement match.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MatchArmSyntax {
    span: Span,
    head: MatchArmHeadSyntax,
    body: StatementSequenceSyntax,
}

impl MatchArmSyntax {
    /// Returns the source extent from the arm introducer through its body.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source-exact pattern label and separating colon.
    pub fn head(&self) -> &MatchArmHeadSyntax {
        &self.head
    }

    /// Returns the structural pattern attached to this arm.
    pub fn pattern(&self) -> &MatchArmPatternSyntax {
        self.head.pattern()
    }

    /// Returns source statements executed when this arm is selected.
    pub fn body(&self) -> &StatementSequenceSyntax {
        &self.body
    }
}

/// Source punctuation shared by statement and expression match arms.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MatchArmHeadSyntax {
    span: Span,
    case_token: Option<SyntaxToken>,
    pattern: MatchArmPatternSyntax,
    colon: SyntaxToken,
}

impl MatchArmHeadSyntax {
    /// Returns the complete arm-label extent.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns `case` for explicit patterns or `None` for `default`.
    pub fn case_token(&self) -> Option<&SyntaxToken> {
        self.case_token.as_ref()
    }

    /// Returns the statically comparable arm pattern.
    pub fn pattern(&self) -> &MatchArmPatternSyntax {
        &self.pattern
    }

    /// Returns the colon separating the pattern from its body.
    pub fn colon(&self) -> &SyntaxToken {
        &self.colon
    }
}

/// The statically comparable patterns admitted by the first match surface.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MatchArmPatternSyntax {
    /// An exact case of the scrutinee's nominal enum.
    EnumCase(Box<EnumCasePatternSyntax>),
    /// The explicit `case _` general pattern.
    Wildcard(SyntaxToken),
    /// The `default` sugar for a wildcard arm.
    Default(SyntaxToken),
}

impl MatchArmPatternSyntax {
    /// Returns the source extent covered by this pattern.
    pub fn span(&self) -> Span {
        match self {
            Self::EnumCase(pattern) => pattern.span(),
            Self::Wildcard(token) | Self::Default(token) => token.span(),
        }
    }
}

/// One exact enum-case pattern, optionally qualified by its owner.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCasePatternSyntax {
    span: Span,
    qualification: Option<IdentifierExpressionSyntax>,
    dot: SyntaxToken,
    case_name: SyntaxToken,
    payload: Option<EnumCasePayloadPatternSyntax>,
}

impl EnumCasePatternSyntax {
    /// Returns the complete source extent of the case pattern.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the written enum qualification, if present.
    pub fn qualification(&self) -> Option<&IdentifierExpressionSyntax> {
        self.qualification.as_ref()
    }

    /// Returns the member-selection dot.
    pub fn dot(&self) -> &SyntaxToken {
        &self.dot
    }

    /// Returns the owner-local case spelling.
    pub fn case_name(&self) -> &SyntaxToken {
        &self.case_name
    }

    /// Returns the positional payload pattern when one was written.
    pub fn payload(&self) -> Option<&EnumCasePayloadPatternSyntax> {
        self.payload.as_ref()
    }
}

/// Source-faithful punctuation and sub-patterns for one enum-case payload.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCasePayloadPatternSyntax {
    span: Span,
    left_parenthesis: SyntaxToken,
    subpatterns: Vec<EnumCasePayloadSubpatternSyntax>,
    comma_tokens: Vec<SyntaxToken>,
    right_parenthesis: SyntaxToken,
}

impl EnumCasePayloadPatternSyntax {
    /// Returns the complete parenthesized source extent.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening parenthesis.
    pub fn left_parenthesis(&self) -> &SyntaxToken {
        &self.left_parenthesis
    }

    /// Returns payload sub-patterns in positional order.
    pub fn subpatterns(&self) -> &[EnumCasePayloadSubpatternSyntax] {
        &self.subpatterns
    }

    /// Returns separators in source order.
    pub fn comma_tokens(&self) -> &[SyntaxToken] {
        &self.comma_tokens
    }

    /// Returns the closing parenthesis.
    pub fn right_parenthesis(&self) -> &SyntaxToken {
        &self.right_parenthesis
    }
}

/// One payload position in the initial positional enum-pattern subset.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EnumCasePayloadSubpatternSyntax {
    /// `let <identifier>` introduces one immutable arm-local binding.
    Binding(EnumCasePayloadBindingPatternSyntax),
    /// `_` explicitly ignores the payload position.
    Wildcard(SyntaxToken),
}

impl EnumCasePayloadSubpatternSyntax {
    /// Returns the complete source extent of this positional sub-pattern.
    pub fn span(&self) -> Span {
        match self {
            Self::Binding(binding) => binding.span(),
            Self::Wildcard(wildcard) => wildcard.span(),
        }
    }
}

/// Source evidence for one `let <identifier>` payload binding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCasePayloadBindingPatternSyntax {
    span: Span,
    let_token: SyntaxToken,
    name: SyntaxToken,
}

impl EnumCasePayloadBindingPatternSyntax {
    /// Returns the complete `let <identifier>` source extent.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `let` introducer.
    pub fn let_token(&self) -> &SyntaxToken {
        &self.let_token
    }

    /// Returns the introduced arm-local spelling.
    pub fn name(&self) -> &SyntaxToken {
        &self.name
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

/// Concrete syntax for one condition-controlled loop statement.
///
/// The condition is retained as an ordinary expression and the body as its
/// exact braced block. Later semantic phases decide whether the expression is
/// contextually convertible to `Bool`; the CST does not encode that judgment
/// or fabricate an unconditional-loop representation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WhileStatementSyntax {
    span: Span,
    while_token: SyntaxToken,
    condition: ExpressionSyntax,
    body: BlockSyntax,
}

impl WhileStatementSyntax {
    /// Returns the source extent from `while` through the body's closing brace.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `while` token that introduces the loop.
    pub fn while_token(&self) -> &SyntaxToken {
        &self.while_token
    }

    /// Returns the ordinary expression evaluated before each iteration.
    pub fn condition(&self) -> &ExpressionSyntax {
        &self.condition
    }

    /// Returns the braced sequence repeated while the condition succeeds.
    pub fn body(&self) -> &BlockSyntax {
        &self.body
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

/// Concrete syntax for one assignment statement.
///
/// Assignment uses the ordinary expression grammar on both sides of its one
/// `=` punctuation token. The destination therefore retains calls, member
/// chains, parentheses, and other expression shapes for semantic place
/// classification instead of being restricted by a second parser grammar.
/// Assignment itself is never an expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AssignmentStatementSyntax {
    span: Span,
    destination: ExpressionSyntax,
    equals: SyntaxToken,
    value: ExpressionSyntax,
    terminator: StatementTerminatorSyntax,
}

impl AssignmentStatementSyntax {
    /// Returns the complete source extent of this assignment statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the ordinary expression to be classified as a destination.
    pub fn destination(&self) -> &ExpressionSyntax {
        &self.destination
    }

    /// Returns the single `=` assignment-punctuation token.
    pub fn equals(&self) -> &SyntaxToken {
        &self.equals
    }

    /// Returns the ordinary expression supplying the replacement value.
    pub fn value(&self) -> &ExpressionSyntax {
        &self.value
    }

    /// Returns how the assignment statement was terminated.
    pub fn terminator(&self) -> &StatementTerminatorSyntax {
        &self.terminator
    }
}

/// Source-exact introducer for one binding statement.
///
/// Lace's declaration-like spellings are contextual identifiers rather than
/// globally reserved tokens. This enum records which binding grammar claimed
/// the token so later phases can consume a typed distinction without comparing
/// raw source text again.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BindingIntroducerSyntax {
    /// The `let` introducer for an immutable local.
    Let(SyntaxToken),
    /// The `var` introducer for a mutable local.
    Var(SyntaxToken),
}

impl BindingIntroducerSyntax {
    /// Returns the contextual identifier token claimed as the introducer.
    pub fn token(&self) -> &SyntaxToken {
        match self {
            Self::Let(token) | Self::Var(token) => token,
        }
    }

    /// Returns the source extent of the introducer token.
    pub fn span(&self) -> Span {
        self.token().span()
    }
}

/// Concrete syntax for one binding statement.
///
/// The node preserves the typed binding introducer independently from its
/// pattern so immutable and mutable bindings share one statement shape without
/// losing their semantic distinction. Semantic checking decides whether the
/// pattern introduces local places, decomposes a product, or explicitly
/// discards all or part of the initializer.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BindingStatementSyntax {
    span: Span,
    introducer: BindingIntroducerSyntax,
    pattern: BindingPatternSyntax,
    equals: SyntaxToken,
    initializer: ExpressionSyntax,
    terminator: StatementTerminatorSyntax,
}

impl BindingStatementSyntax {
    /// Returns the source span covered by this binding statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source-exact kind and token that introduce this binding.
    pub fn introducer(&self) -> &BindingIntroducerSyntax {
        &self.introducer
    }

    /// Returns the binding pattern that receives the initializer.
    pub fn pattern(&self) -> &BindingPatternSyntax {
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

/// Concrete syntax for one irrefutable binding pattern.
///
/// A **binding pattern** has one receiver shape and an optional type ascription
/// over that complete shape. Tuple children are binding patterns in their own
/// right, so syntax preserves nested structure even while the first semantic
/// implementation deliberately accepts only one outer product.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BindingPatternSyntax {
    span: Span,
    kind: BindingPatternKindSyntax,
    type_ascription: Option<BindingPatternTypeAscriptionSyntax>,
}

impl BindingPatternSyntax {
    /// Returns the source span covered by this complete pattern.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source-exact receiver shape.
    pub fn kind(&self) -> &BindingPatternKindSyntax {
        &self.kind
    }

    /// Returns the whole-pattern type ascription, when one was written.
    pub fn type_ascription(&self) -> Option<&BindingPatternTypeAscriptionSyntax> {
        self.type_ascription.as_ref()
    }
}

/// The source-exact receiver shape of one binding pattern.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BindingPatternKindSyntax {
    /// The identifier token written as this pattern atom.
    Identifier(SyntaxToken),
    /// The `_` token written as this pattern atom.
    Wildcard(SyntaxToken),
    /// A structural tuple decomposed by source-order child patterns.
    Tuple(TupleBindingPatternSyntax),
}

impl BindingPatternKindSyntax {
    /// Returns the identifier or wildcard token for a leaf pattern.
    pub fn leaf_token(&self) -> Option<&SyntaxToken> {
        match self {
            BindingPatternKindSyntax::Identifier(token)
            | BindingPatternKindSyntax::Wildcard(token) => Some(token),
            BindingPatternKindSyntax::Tuple(_) => None,
        }
    }

    /// Returns the source span covered by this receiver shape.
    pub fn span(&self) -> Span {
        match self {
            BindingPatternKindSyntax::Identifier(token)
            | BindingPatternKindSyntax::Wildcard(token) => token.span(),
            BindingPatternKindSyntax::Tuple(tuple) => tuple.span(),
        }
    }
}

/// Source-exact punctuation and children of one tuple binding pattern.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TupleBindingPatternSyntax {
    span: Span,
    left_parenthesis: SyntaxToken,
    elements: Vec<BindingPatternSyntax>,
    comma_tokens: Vec<SyntaxToken>,
    right_parenthesis: SyntaxToken,
}

impl TupleBindingPatternSyntax {
    /// Returns the complete parenthesized source extent.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening parenthesis.
    pub fn left_parenthesis(&self) -> &SyntaxToken {
        &self.left_parenthesis
    }

    /// Returns child binding patterns in logical tuple order.
    pub fn elements(&self) -> &[BindingPatternSyntax] {
        &self.elements
    }

    /// Returns written comma punctuation in source order.
    pub fn comma_tokens(&self) -> &[SyntaxToken] {
        &self.comma_tokens
    }

    /// Returns the closing parenthesis.
    pub fn right_parenthesis(&self) -> &SyntaxToken {
        &self.right_parenthesis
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
    /// An array literal whose elements remain in written evaluation order.
    ArrayLiteral(Box<ArrayLiteralExpressionSyntax>),
    /// A fixed Array that evaluates one element and copies it a known number of times.
    RepeatedArray(Box<RepeatedArrayExpressionSyntax>),
    /// An integer literal expression.
    IntegerLiteral(LiteralExpressionSyntax),
    /// A reserved `true` or `false` literal classified in expression context.
    BooleanLiteral(BooleanLiteralExpressionSyntax),
    /// A string literal expression.
    StringLiteral(LiteralExpressionSyntax),
    /// The source primitive `-` applied directly to an integer literal.
    ///
    /// The sign remains a distinct token in the CST.  Semantic checking, not
    /// lexing, combines it with the magnitude under the type expected at the
    /// use site.
    PrefixOperator(Box<PrefixOperatorExpressionSyntax>),
    /// An identifier expression.
    Identifier(IdentifierExpressionSyntax),
    /// A function-call expression.
    Call(Box<CallExpressionSyntax>),
    /// A postfix subscript access with source-ordered arguments.
    SubscriptAccess(Box<SubscriptAccessExpressionSyntax>),
    /// An exact call authorized by a trivia-separated contextual `unsafe` prefix.
    UnsafeCall(Box<UnsafeCallExpressionSyntax>),
    /// An exhaustive value-producing structural choice.
    Match(Box<MatchExpressionSyntax>),
    /// A source-level function type introduced by trivia-separated `Func`.
    ///
    FunctionType(Box<FunctionTypeExpressionSyntax>),
    /// A contextual `Array [N] T` type expression.
    ArrayType(Box<ArrayTypeExpressionSyntax>),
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
            ExpressionSyntax::ArrayLiteral(expression) => expression.span(),
            ExpressionSyntax::RepeatedArray(expression) => expression.span(),
            ExpressionSyntax::IntegerLiteral(expression)
            | ExpressionSyntax::StringLiteral(expression) => expression.span(),
            ExpressionSyntax::BooleanLiteral(expression) => expression.span(),
            ExpressionSyntax::PrefixOperator(expression) => expression.span(),
            ExpressionSyntax::Identifier(expression) => expression.span(),
            ExpressionSyntax::Call(expression) => expression.span(),
            ExpressionSyntax::SubscriptAccess(expression) => expression.span(),
            ExpressionSyntax::UnsafeCall(expression) => expression.span(),
            ExpressionSyntax::Match(expression) => expression.span(),
            ExpressionSyntax::FunctionType(expression) => expression.span(),
            ExpressionSyntax::ArrayType(expression) => expression.span(),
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

/// Concrete syntax for one value-producing match expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MatchExpressionSyntax {
    span: Span,
    match_token: SyntaxToken,
    scrutinee: Box<ExpressionSyntax>,
    left_brace: SyntaxToken,
    arms: Vec<MatchExpressionArmSyntax>,
    right_brace: SyntaxToken,
}

impl MatchExpressionSyntax {
    /// Returns the complete source extent of this match expression.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `match` introducer.
    pub fn match_token(&self) -> &SyntaxToken {
        &self.match_token
    }

    /// Returns the expression evaluated once before arm selection.
    pub fn scrutinee(&self) -> &ExpressionSyntax {
        &self.scrutinee
    }

    /// Returns the opening arm-list brace.
    pub fn left_brace(&self) -> &SyntaxToken {
        &self.left_brace
    }

    /// Returns source-written value arms in presentation order.
    pub fn arms(&self) -> &[MatchExpressionArmSyntax] {
        &self.arms
    }

    /// Returns the closing arm-list brace.
    pub fn right_brace(&self) -> &SyntaxToken {
        &self.right_brace
    }
}

/// One pattern and result expression in a match expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MatchExpressionArmSyntax {
    span: Span,
    head: MatchArmHeadSyntax,
    expression: ExpressionSyntax,
}

impl MatchExpressionArmSyntax {
    /// Returns the source extent from the arm introducer through its result.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source-exact pattern label and separating colon.
    pub fn head(&self) -> &MatchArmHeadSyntax {
        &self.head
    }

    /// Returns the structural pattern attached to this arm.
    pub fn pattern(&self) -> &MatchArmPatternSyntax {
        self.head.pattern()
    }

    /// Returns the value expression produced by this arm.
    pub fn expression(&self) -> &ExpressionSyntax {
        &self.expression
    }
}

/// Concrete syntax for a `Func (...) -> Result` function type.
///
/// A function type owns external labels and parameter type expressions, but it
/// has no internal parameter bindings. This is intentionally distinct from a
/// declaration [`ParameterListSyntax`].
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionTypeExpressionSyntax {
    span: Span,
    func_token: SyntaxToken,
    parameters: FunctionTypeParameterListSyntax,
    unsafe_token: Option<SyntaxToken>,
    arrow: SyntaxToken,
    result_type: ExpressionSyntax,
}

impl FunctionTypeExpressionSyntax {
    /// Returns the complete source span of this function type.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the required `Func` introducer.
    ///
    pub fn func_token(&self) -> &SyntaxToken {
        &self.func_token
    }

    /// Returns the function-type parameter list.
    ///
    pub fn parameters(&self) -> &FunctionTypeParameterListSyntax {
        &self.parameters
    }

    /// Returns the contextual `unsafe` effect token, if one was written.
    pub fn unsafe_token(&self) -> Option<&SyntaxToken> {
        self.unsafe_token.as_ref()
    }

    /// Returns the arrow separating parameters from the result type.
    ///
    pub fn arrow(&self) -> &SyntaxToken {
        &self.arrow
    }

    /// Returns the ordinary expression written as the result type.
    ///
    pub fn result_type(&self) -> &ExpressionSyntax {
        &self.result_type
    }
}

/// Parenthesized parameters belonging to a function type.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionTypeParameterListSyntax {
    span: Span,
    left_parenthesis: SyntaxToken,
    parameters: Vec<FunctionTypeParameterSyntax>,
    comma_tokens: Vec<SyntaxToken>,
    right_parenthesis: SyntaxToken,
}

impl FunctionTypeParameterListSyntax {
    /// Returns the source span covered by the parameter list.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening parenthesis.
    ///
    pub fn left_parenthesis(&self) -> &SyntaxToken {
        &self.left_parenthesis
    }

    /// Returns function-type parameters in source order.
    ///
    pub fn parameters(&self) -> &[FunctionTypeParameterSyntax] {
        &self.parameters
    }

    /// Returns comma separators in source order.
    ///
    pub fn comma_tokens(&self) -> &[SyntaxToken] {
        &self.comma_tokens
    }

    /// Returns the closing parenthesis.
    ///
    pub fn right_parenthesis(&self) -> &SyntaxToken {
        &self.right_parenthesis
    }
}

/// One optional external label, passing mode, and type inside a function type.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionTypeParameterSyntax {
    span: Span,
    label_clause: Option<ExternalLabelClauseSyntax>,
    passing_mode: Option<PassingModeSyntax>,
    type_expression: ExpressionSyntax,
}

impl FunctionTypeParameterSyntax {
    /// Returns the complete source span of this parameter.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the optional external-label clause.
    ///
    pub fn label_clause(&self) -> Option<&ExternalLabelClauseSyntax> {
        self.label_clause.as_ref()
    }

    /// Returns the external label token, if one was written.
    ///
    pub fn external_label(&self) -> Option<&SyntaxToken> {
        self.label_clause
            .as_ref()
            .map(ExternalLabelClauseSyntax::label)
    }

    /// Returns the label colon, if one was written.
    ///
    pub fn colon(&self) -> Option<&SyntaxToken> {
        self.label_clause
            .as_ref()
            .map(ExternalLabelClauseSyntax::colon)
    }

    /// Returns the explicitly written non-default passing mode.
    ///
    pub fn passing_mode(&self) -> Option<&PassingModeSyntax> {
        self.passing_mode.as_ref()
    }

    /// Returns the ordinary expression written as the parameter type.
    ///
    pub fn type_expression(&self) -> &ExpressionSyntax {
        &self.type_expression
    }
}

/// Concrete syntax for the contextual `Array [N] T` type form.
///
/// Dimensions remain in source order. Semantic checking folds them right
/// around `element_type`, so `Array [N][M] T` denotes an `N`-element array of
/// `M`-element arrays. Keeping this node distinct from postfix subscripting and
/// generic application preserves the bracket spelling and lets the reserved
/// empty dimension remain explicit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArrayTypeExpressionSyntax {
    span: Span,
    array_token: SyntaxToken,
    dimensions: Vec<ArrayTypeDimensionSyntax>,
    element_type: ExpressionSyntax,
}

impl ArrayTypeExpressionSyntax {
    /// Returns the source extent from `Array` through the element type.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `Array` introducer.
    pub fn array_token(&self) -> &SyntaxToken {
        &self.array_token
    }

    /// Returns dimensions in written, outermost-to-innermost order.
    pub fn dimensions(&self) -> &[ArrayTypeDimensionSyntax] {
        &self.dimensions
    }

    /// Returns the complete postfix expression written as the element type.
    pub fn element_type(&self) -> &ExpressionSyntax {
        &self.element_type
    }
}

/// One bracketed dimension in an [`ArrayTypeExpressionSyntax`].
///
/// `None` retains the reserved unknown-count `[]` spelling. A present count is
/// one complete ordinary expression bounded by the brackets; semantic checking
/// decides whether it is a supported compile-time `Int`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArrayTypeDimensionSyntax {
    span: Span,
    left_bracket: SyntaxToken,
    count: Option<ExpressionSyntax>,
    right_bracket: SyntaxToken,
}

impl ArrayTypeDimensionSyntax {
    /// Returns the extent of this bracket pair and its optional count.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening `[` delimiter.
    pub fn left_bracket(&self) -> &SyntaxToken {
        &self.left_bracket
    }

    /// Returns the fixed-count expression, or `None` for reserved `[]`.
    pub fn count(&self) -> Option<&ExpressionSyntax> {
        self.count.as_ref()
    }

    /// Returns the closing `]` delimiter.
    pub fn right_bracket(&self) -> &SyntaxToken {
        &self.right_bracket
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
/// after the surrounding grammar has selected expression position. External-
/// label grammar classifies label position first and therefore retains these
/// spellings as label tokens.
///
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
/// provenance. A trailing comma belongs to the tuple's separator sequence
/// without creating another element, so clients can distinguish `(a, b)` from
/// `(a, b,)` without reconstructing punctuation.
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

    /// Returns comma separators in source order, including a trailing comma.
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

/// Concrete syntax for an array literal.
///
/// Delimiters, elements, and commas remain distinct and in source order so
/// semantic checking, diagnostics, and formatting can preserve the language's
/// left-to-right initializer contract. An optional trailing comma contributes
/// one more comma token without manufacturing an element. The empty form is
/// represented by empty element and comma sequences rather than a separate
/// syntax category.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArrayLiteralExpressionSyntax {
    span: Span,
    left_bracket: SyntaxToken,
    elements: Vec<ExpressionSyntax>,
    comma_tokens: Vec<SyntaxToken>,
    right_bracket: SyntaxToken,
}

/// Concrete syntax for `[element; count]` repeated fixed-Array construction.
///
/// The semicolon distinguishes one evaluated element from the compile-time
/// repetition count. Keeping those expressions in named roles, rather than
/// manufacturing an ordinary initializer list, preserves the language
/// contract that the element is evaluated exactly once even when the count is
/// zero.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RepeatedArrayExpressionSyntax {
    span: Span,
    left_bracket: SyntaxToken,
    element: ExpressionSyntax,
    semicolon_token: SyntaxToken,
    count: ExpressionSyntax,
    right_bracket: SyntaxToken,
}

impl RepeatedArrayExpressionSyntax {
    /// Returns the source span from the opening through the closing bracket.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening `[` token.
    pub fn left_bracket(&self) -> &SyntaxToken {
        &self.left_bracket
    }

    /// Returns the sole expression that will be evaluated before copying.
    pub fn element(&self) -> &ExpressionSyntax {
        &self.element
    }

    /// Returns the semicolon that distinguishes element from count.
    pub fn semicolon_token(&self) -> &SyntaxToken {
        &self.semicolon_token
    }

    /// Returns the expression required to normalize to a compile-time count.
    pub fn count(&self) -> &ExpressionSyntax {
        &self.count
    }

    /// Returns the closing `]` token.
    pub fn right_bracket(&self) -> &SyntaxToken {
        &self.right_bracket
    }
}

impl ArrayLiteralExpressionSyntax {
    /// Returns the source span from the opening through the closing bracket.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the opening `[` token.
    pub fn left_bracket(&self) -> &SyntaxToken {
        &self.left_bracket
    }

    /// Returns element expressions in written evaluation order.
    pub fn elements(&self) -> &[ExpressionSyntax] {
        &self.elements
    }

    /// Returns separators, including an optional trailing comma.
    pub fn comma_tokens(&self) -> &[SyntaxToken] {
        &self.comma_tokens
    }

    /// Returns the closing `]` token.
    pub fn right_bracket(&self) -> &SyntaxToken {
        &self.right_bracket
    }
}

/// Concrete syntax for the narrow source-level prefix primitive.
///
/// General prefix-operator lookup remains outside the current executable
/// subset. This node represents only the standard `-` token immediately
/// followed by an integer literal.  Keeping the operator and magnitude
/// separate is essential for asymmetric signed ranges: the magnitude in the
/// spelling of the minimum signed value is one greater than the largest
/// positive value of the same type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrefixOperatorExpressionSyntax {
    span: Span,
    operator: SyntaxToken,
    operand: ExpressionSyntax,
}

impl PrefixOperatorExpressionSyntax {
    /// Returns the source span from the operator through its operand.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact source operator token.
    pub fn operator(&self) -> &SyntaxToken {
        &self.operator
    }

    /// Returns the unsigned integer-literal operand.
    pub fn operand(&self) -> &ExpressionSyntax {
        &self.operand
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

/// Concrete syntax for applying subscript arguments to an expression.
///
/// A **subscript access** retains its complete bracketed argument list without
/// deciding what operation the base provides. Each [`CallArgumentSyntax`] keeps
/// an optional external label together with its value expression, matching the
/// common call-site argument grammar. Empty, multi-argument, labeled, and
/// trailing-comma forms are therefore structurally valid CST; semantic checking
/// applies the arity, label, and type rules of the selected subscript operation.
/// This separation lets diagnostics refer to the exact written list instead of
/// forcing the parser to encode the current fixed-`Array` subset.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SubscriptAccessExpressionSyntax {
    span: Span,
    base: ExpressionSyntax,
    left_bracket: SyntaxToken,
    arguments: Vec<CallArgumentSyntax>,
    comma_tokens: Vec<SyntaxToken>,
    right_bracket: SyntaxToken,
}

impl SubscriptAccessExpressionSyntax {
    /// Returns the source span covered by this subscript access.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the expression whose subscript operation is selected.
    pub fn base(&self) -> &ExpressionSyntax {
        &self.base
    }

    /// Returns the opening bracket.
    pub fn left_bracket(&self) -> &SyntaxToken {
        &self.left_bracket
    }

    /// Returns subscript arguments in source order.
    pub fn arguments(&self) -> &[CallArgumentSyntax] {
        &self.arguments
    }

    /// Returns comma separators, including a trailing comma when present.
    pub fn comma_tokens(&self) -> &[SyntaxToken] {
        &self.comma_tokens
    }

    /// Returns the closing bracket.
    pub fn right_bracket(&self) -> &SyntaxToken {
        &self.right_bracket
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

    /// Reports whether the selected member was written as a positional integer.
    ///
    /// Integer members belong to tuple-element access rather than named member
    /// lookup. Exposing that syntactic category lets semantic clients preserve
    /// the distinction without depending directly on the lexer token enum.
    pub fn member_is_positional(&self) -> bool {
        self.member.kind() == &TokenKind::IntegerLiteral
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
    arguments: Vec<CallArgumentSyntax>,
    comma_tokens: Vec<SyntaxToken>,
    right_parenthesis: SyntaxToken,
}

/// Concrete syntax for one exact call authorized by `unsafe`.
///
/// The contextual prefix is distinct from the call it authorizes so semantic
/// checking can retain both the programmer's acknowledgment and the ordinary
/// call structure. Requiring a [`CallExpressionSyntax`] here prevents the
/// marker from becoming a broad region around an arbitrary expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnsafeCallExpressionSyntax {
    span: Span,
    unsafe_token: SyntaxToken,
    call: Box<CallExpressionSyntax>,
}

impl UnsafeCallExpressionSyntax {
    /// Returns the complete source span from `unsafe` through the call.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the contextual `unsafe` authorization token.
    pub fn unsafe_token(&self) -> &SyntaxToken {
        &self.unsafe_token
    }

    /// Returns the one exact call authorized by this expression.
    pub fn call(&self) -> &CallExpressionSyntax {
        &self.call
    }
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
    ///
    pub fn arguments(&self) -> &[CallArgumentSyntax] {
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

/// One optional external label, passing mode, and value at a call site.
///
/// Keeping label punctuation, an explicit mode marker, and the value in one
/// record preserves source provenance and prevents semantic clients from
/// accidentally pairing parallel argument properties by index.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallArgumentSyntax {
    span: Span,
    label_clause: Option<ExternalLabelClauseSyntax>,
    passing_mode: Option<PassingModeSyntax>,
    expression: ExpressionSyntax,
}

impl CallArgumentSyntax {
    /// Returns the complete source span of this argument.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the optional external-label clause.
    ///
    pub fn label_clause(&self) -> Option<&ExternalLabelClauseSyntax> {
        self.label_clause.as_ref()
    }

    /// Returns the external label token, if one was written.
    ///
    pub fn external_label(&self) -> Option<&SyntaxToken> {
        self.label_clause
            .as_ref()
            .map(ExternalLabelClauseSyntax::label)
    }

    /// Returns the label colon, if one was written.
    ///
    pub fn colon(&self) -> Option<&SyntaxToken> {
        self.label_clause
            .as_ref()
            .map(ExternalLabelClauseSyntax::colon)
    }

    /// Returns the explicitly written non-default passing mode.
    ///
    pub fn passing_mode(&self) -> Option<&PassingModeSyntax> {
        self.passing_mode.as_ref()
    }

    /// Returns the value expression supplied by this argument.
    ///
    pub fn expression(&self) -> &ExpressionSyntax {
        &self.expression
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

/// Parses an enum-body element sequence without owning declaration braces.
pub fn parse_enum_body_element_sequence(
    lexed_code_block: &LexedCodeBlock,
    range: TokenRange,
) -> Result<EnumBodyElementSequenceSyntax, ParseError> {
    if range.end() > lexed_code_block.tokens().len() {
        return Err(range_out_of_bounds_error(lexed_code_block, range));
    }

    Parser::new(lexed_code_block, range).parse_enum_body_element_sequence()
}

/// Parses a struct-body element sequence without its owning declaration braces.
///
/// This entry point is intended for literate scrap definition bodies referenced
/// from field position. Direct struct declarations use the same element parser
/// internally, so the two source locations cannot drift into separate grammars.
///
pub fn parse_struct_body_element_sequence(
    lexed_code_block: &LexedCodeBlock,
    range: TokenRange,
) -> Result<StructBodyElementSequenceSyntax, ParseError> {
    if range.end() > lexed_code_block.tokens().len() {
        return Err(range_out_of_bounds_error(lexed_code_block, range));
    }

    Parser::new(lexed_code_block, range).parse_struct_body_element_sequence()
}

/// Parses definition bodies resolved for one declaration-position scrap reference.
///
/// The code-block indexes are local to the document represented by `graph` and
/// `lexed_code_blocks`. The returned syntax is associated with the preserved
/// reference node; it does not replace the reference with expanded tokens.
/// Definition bodies intentionally use broad module grammar. A later client
/// must validate declarations that have narrower placement, such as imports,
/// against the reference's actual expansion context.
///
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

/// Parses definitions resolved for one struct-body scrap reference.
///
/// Every definition is parsed as an ordered field-position sequence rather
/// than a module or statement body. Parse failures retain a secondary label on
/// the reference that selected this grammar.
///
pub fn parse_resolved_struct_body_scrap_reference(
    lexed_code_blocks: &[LexedCodeBlock],
    graph: &ResolvedScrapGraph,
    reference_code_block_index: usize,
    reference: &ScrapReferenceSyntax,
) -> Result<ParsedStructBodyScrapReference, ParseError> {
    let resolved_reference = graph
        .references()
        .iter()
        .find(|resolved_reference| {
            resolved_reference.reference().code_block_index() == reference_code_block_index
                && resolved_reference.reference().token_index() == reference.token().token_index()
        })
        .ok_or_else(|| {
            resolved_struct_body_scrap_reference_not_found_error(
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
        let body = parse_struct_body_element_sequence(lexed_code_block, definition.body())
            .map_err(|source| {
                source
                    .with_secondary_label(Label::new(
                        reference.span(),
                        format!(
                            "scrap reference `{}` is parsed as struct fields here",
                            reference.raw_name()
                        ),
                    ))
                    .with_note(format!(
                        "while parsing definition of struct-body scrap `{}`",
                        definition.raw_name()
                    ))
            })?;

        definition_bodies.push(ParsedStructBodyScrapDefinition {
            code_block_index: definition.code_block_index(),
            introduction_token_index: definition.introduction_token_index(),
            introduction_span: definition.span(),
            raw_name: definition.raw_name().to_owned(),
            body,
        });
    }

    Ok(ParsedStructBodyScrapReference {
        reference_code_block_index,
        reference: reference.clone(),
        definition_bodies,
    })
}

/// Parses definitions resolved for one enum-body scrap reference.
///
/// Every definition uses the same case-position grammar as a direct enum body.
/// The preserved reference and definition coordinates let semantic indexing
/// flatten the inventory without losing visibility provenance.
pub fn parse_resolved_enum_body_scrap_reference(
    lexed_code_blocks: &[LexedCodeBlock],
    graph: &ResolvedScrapGraph,
    reference_code_block_index: usize,
    reference: &ScrapReferenceSyntax,
) -> Result<ParsedEnumBodyScrapReference, ParseError> {
    let resolved_reference = graph
        .references()
        .iter()
        .find(|resolved_reference| {
            resolved_reference.reference().code_block_index() == reference_code_block_index
                && resolved_reference.reference().token_index() == reference.token().token_index()
        })
        .ok_or_else(|| {
            resolved_enum_body_scrap_reference_not_found_error(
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
        let body = parse_enum_body_element_sequence(lexed_code_block, definition.body()).map_err(
            |source| {
                source
                    .with_secondary_label(Label::new(
                        reference.span(),
                        format!(
                            "scrap reference `{}` is parsed as enum cases here",
                            reference.raw_name()
                        ),
                    ))
                    .with_note(format!(
                        "while parsing definition of enum-body scrap `{}`",
                        definition.raw_name()
                    ))
            },
        )?;

        definition_bodies.push(ParsedEnumBodyScrapDefinition {
            code_block_index: definition.code_block_index(),
            introduction_token_index: definition.introduction_token_index(),
            introduction_span: definition.span(),
            raw_name: definition.raw_name().to_owned(),
            body,
        });
    }

    Ok(ParsedEnumBodyScrapReference {
        reference_code_block_index,
        reference: reference.clone(),
        definition_bodies,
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
    EnumDeclaration,
    FunctionDeclaration,
    IfStatement,
    InterfaceDeclaration,
    ImplementationDeclaration,
    MatchStatement,
    PrecedenceGroupDeclaration,
    ReturnStatement,
    StructDeclaration,
    WhileStatement,
}

/// Source head whose condition is parsed by the shared statement-condition
/// grammar.
///
/// Keeping the head explicit centralizes ordinary-expression admission while
/// preserving construct-specific missing-condition and selected-subset
/// diagnostics. The parser does not infer semantics from this classification.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum StatementConditionHead {
    If,
    ElseIf,
    While,
}

impl StatementConditionHead {
    fn missing_condition_diagnostic(self) -> (&'static str, &'static str) {
        match self {
            StatementConditionHead::If => (
                "expected a condition after `if`",
                "this `if` has no condition expression",
            ),
            StatementConditionHead::ElseIf => (
                "expected a condition after `else if`",
                "this `else if` has no condition expression",
            ),
            StatementConditionHead::While => (
                "expected a condition after `while`",
                "this `while` has no condition expression",
            ),
        }
    }

    fn ordinary_condition_label(self) -> &'static str {
        match self {
            StatementConditionHead::If | StatementConditionHead::ElseIf => {
                "this initial conditional subset accepts an ordinary expression condition"
            }
            StatementConditionHead::While => {
                "this initial while subset accepts an ordinary expression condition"
            }
        }
    }
}

/// A context-sensitive token that delimits an expression without belonging to
/// the ordinary expression grammar.
///
/// A closing generic angle is lexed as an operator, so an expression parser
/// that merely collects operator tokens would otherwise absorb `>` (or the
/// leading angle of `>>`) as an infix operation.  Keeping this boundary as an
/// explicit parser input confines that exception to angle-delimited lists;
/// ordinary expressions remain free to use `>` as an operator.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ExpressionBoundary {
    Ordinary,
    ClosingAngle,
}

/// Whether expression parsing is producing committed CST or probing structure.
///
/// A generic-application probe admits the reserved shapes of prefix and postfix
/// operators so `Foo<+value>` can establish its complete angle suffix before
/// the selected-subset diagnostic for `+` is emitted. Each failed attempt rolls
/// back; a successful attempt may publish only ordinary CST, never the
/// probe-only placeholder shapes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ExpressionParsePurpose {
    Committed,
    GenericApplicationProbe,
}

/// One ambiguous structural choice explored by generic-application probing.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum GenericProbeDecisionKind {
    NestedApplication,
    ClosingAngle,
}

/// A prescribed choice for one decision encountered during a probe attempt.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct GenericProbeDecision {
    kind: GenericProbeDecisionKind,
    choose_delimited_form: bool,
}

/// Backtracking state shared by every nested choice in one outer probe.
#[derive(Clone, Debug, Default)]
struct GenericApplicationProbeState {
    decisions: Vec<GenericProbeDecision>,
    next_decision: usize,
    reserved_operator_error: Option<ParseError>,
}

/// Non-angle grouping tracked by malformed generic-candidate recovery.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum GroupingDelimiter {
    Parenthesis,
    Bracket,
    Brace,
}

impl SyntaxConstruct {
    fn category(self) -> SyntaxCategory {
        match self {
            SyntaxConstruct::AliasDeclaration
            | SyntaxConstruct::EnumDeclaration
            | SyntaxConstruct::FunctionDeclaration
            | SyntaxConstruct::InterfaceDeclaration
            | SyntaxConstruct::ImplementationDeclaration
            | SyntaxConstruct::PrecedenceGroupDeclaration
            | SyntaxConstruct::StructDeclaration => SyntaxCategory::Declaration,
            SyntaxConstruct::BindingStatement
            | SyntaxConstruct::IfStatement
            | SyntaxConstruct::MatchStatement
            | SyntaxConstruct::ReturnStatement
            | SyntaxConstruct::WhileStatement => SyntaxCategory::Statement,
        }
    }
}

#[derive(Clone, Debug)]
struct SyntaxRegistry {
    by_introducer: HashMap<&'static str, Vec<SyntaxConstruct>>,
}

impl SyntaxRegistry {
    fn standard() -> Self {
        let mut registry = Self {
            by_introducer: HashMap::new(),
        };

        registry.register("alias", SyntaxConstruct::AliasDeclaration);
        registry.register("enum", SyntaxConstruct::EnumDeclaration);
        registry.register("func", SyntaxConstruct::FunctionDeclaration);
        registry.register("interface", SyntaxConstruct::InterfaceDeclaration);
        registry.register("implement", SyntaxConstruct::ImplementationDeclaration);
        registry.register("precedence", SyntaxConstruct::PrecedenceGroupDeclaration);
        registry.register("struct", SyntaxConstruct::StructDeclaration);
        registry.register("if", SyntaxConstruct::IfStatement);
        registry.register("let", SyntaxConstruct::BindingStatement);
        registry.register("var", SyntaxConstruct::BindingStatement);
        registry.register("return", SyntaxConstruct::ReturnStatement);
        registry.register("match", SyntaxConstruct::MatchStatement);
        registry.register("while", SyntaxConstruct::WhileStatement);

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

#[derive(Clone, Debug)]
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
    expression_parse_purpose: ExpressionParsePurpose,
    generic_application_probe: Option<GenericApplicationProbeState>,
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
            expression_parse_purpose: ExpressionParsePurpose::Committed,
            generic_application_probe: None,
            registry: SyntaxRegistry::standard(),
            context_stack: Vec::new(),
        }
    }

    fn parse_module(mut self) -> Result<ModuleSyntax, ParseError> {
        self.context_stack.push("while parsing a module chunk");

        let mut declarations = Vec::new();

        while !self.is_at_end() {
            declarations.push(self.parse_top_level_declaration()?);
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

    fn parse_struct_body_element_sequence(
        mut self,
    ) -> Result<StructBodyElementSequenceSyntax, ParseError> {
        self.context_stack
            .push("while parsing a struct-body scrap definition");

        let mut elements = Vec::new();
        while !self.is_at_end() {
            elements.push(self.parse_struct_body_element()?);
        }

        self.context_stack.pop();

        Ok(StructBodyElementSequenceSyntax {
            span: range_span(self.lexed_code_block, self.range),
            elements,
        })
    }

    fn parse_enum_body_element_sequence(
        mut self,
    ) -> Result<EnumBodyElementSequenceSyntax, ParseError> {
        self.context_stack
            .push("while parsing an enum-body scrap definition");

        let mut elements = Vec::new();
        while !self.is_at_end() {
            elements.push(self.parse_enum_body_element()?);
        }

        self.context_stack.pop();

        Ok(EnumBodyElementSequenceSyntax {
            span: range_span(self.lexed_code_block, self.range),
            elements,
        })
    }

    /// Parses a declaration admitted specifically at module-chunk scope.
    ///
    /// Whole-module imports, foreign functions, and compiler-bound declarations
    /// deliberately bypass the ordinary declaration registry because their
    /// placement is narrower than an implementation body's general declaration
    /// grammar. Keeping these decisions at the module root prevents nested
    /// syntax from acquiring a misleading valid shape.
    fn parse_top_level_declaration(&mut self) -> Result<DeclarationSyntax, ParseError> {
        if self.current_token_is_contextual_identifier("import") {
            return self
                .parse_import_declaration()
                .map(Box::new)
                .map(DeclarationSyntax::Import);
        }
        if self.current_token_is_contextual_identifier("from") {
            return Err(self.error_at_current(
                "selective import declarations are not specified yet",
                "write a whole-module `import ModuleName` declaration",
            ));
        }
        if self.current_token_is_contextual_identifier("public")
            && self.next_token_is_contextual_identifier("import")
            && !self.next_token_starts_line()
        {
            return Err(self.error_at_current(
                "import reexports are not specified yet",
                "the initial import form has no visibility modifier",
            ));
        }
        if self.current_token_is_contextual_identifier("foreign") {
            return self
                .parse_foreign_function_declaration()
                .map(Box::new)
                .map(DeclarationSyntax::Foreign);
        }
        if self.current_token_is_contextual_identifier("kernel") {
            return self
                .parse_kernel_declaration()
                .map(Box::new)
                .map(DeclarationSyntax::Kernel);
        }
        if self.current_token_is_contextual_identifier("core") {
            return self.parse_core_declaration();
        }
        if self.current_token_is_contextual_identifier("target") {
            return self
                .parse_target_facility_declaration()
                .map(Box::new)
                .map(DeclarationSyntax::TargetFacility);
        }

        self.parse_declaration()
    }

    /// Parses the source-faithful `import ModuleName` form.
    ///
    /// The line after a bare `import` begins a new declaration rather than
    /// supplying a delayed module name. Under the parser's first-error contract,
    /// that boundary produces a focused diagnostic rather than a recovery CST.
    /// Once the name is present, selected future suffixes receive their own
    /// diagnostics before the shared terminator representation records a
    /// semicolon or implicit boundary.
    fn parse_import_declaration(&mut self) -> Result<ImportDeclarationSyntax, ParseError> {
        self.context_stack
            .push("while parsing a whole-module import declaration");

        let result = (|| {
            let import_token =
                self.expect_contextual_identifier("import", "the contextual `import` introducer")?;
            if self.is_at_end() || self.current_token_starts_line() {
                return Err(self.error_at_span(
                    import_token.span(),
                    "expected a module name after `import`",
                    "this import declaration has no module name",
                ));
            }
            if self.current_token_kind() != Some(&TokenKind::Identifier) {
                return Err(self.error_at_current(
                    "expected a module name after `import`",
                    "this token cannot name a module",
                ));
            }

            let module_name = self.expect_user_defined_name("import module name")?;
            if self.current_token_kind() == Some(&TokenKind::Dot)
                && !self.current_token_starts_line()
            {
                return Err(self.error_at_current(
                    "dotted import paths are not specified yet",
                    "the initial import form accepts one top-level module name",
                ));
            }
            if self.current_token_is_contextual_identifier("as")
                && !self.current_token_starts_line()
            {
                return Err(self.error_at_current(
                    "import aliases are not specified yet",
                    "this alias clause is outside the whole-module import form",
                ));
            }
            if self.current_token_kind() == Some(&TokenKind::Comma)
                && !self.current_token_starts_line()
            {
                return Err(self.error_at_current(
                    "selective import declarations are not specified yet",
                    "write one whole-module import declaration per module",
                ));
            }

            let terminator = self.parse_import_declaration_terminator()?;
            let end_span = terminator
                .semicolon()
                .map_or_else(|| module_name.span(), SyntaxToken::span);
            let span = span_between(import_token.span(), end_span);

            Ok(ImportDeclarationSyntax {
                span,
                import_token,
                module_name,
                terminator,
            })
        })();

        self.context_stack.pop();
        result
    }

    /// Preserves one complete bodyless foreign function declaration.
    ///
    /// This syntax stage divides the source into a linkage claim and a Lace
    /// callable signature. It checks only the closed grammar needed to retain
    /// those parts: a plain literal pair, the exact `symbol:` label, an unsafe
    /// function signature, and an explicit semicolon. Calling-convention
    /// recognition, literal decoding, target checks, ABI normalization, and
    /// symbol identity all require semantic context and remain outside this
    /// operation.
    fn parse_foreign_function_declaration(
        &mut self,
    ) -> Result<ForeignFunctionDeclarationSyntax, ParseError> {
        self.context_stack
            .push("while parsing a foreign function declaration");

        let result = (|| {
            let linkage = self.parse_foreign_linkage_clause()?;

            // Once `foreign(...)` has selected this grammar, the required
            // callable effect and kind receive construct-specific ownership.
            // Looking through `unsafe` before invoking the shared signature
            // parser keeps a malformed successor's label on that successor.
            if !self.current_token_is_contextual_identifier("unsafe") {
                return Err(self.error_at_current(
                    "expected `unsafe` after foreign linkage clause",
                    "every foreign function has an explicit unsafe callable contract",
                ));
            }
            if !self.next_token_is_contextual_identifier("func") {
                self.consume_current_token()?;
                return Err(self.error_at_current(
                    "expected `func` after `unsafe` in foreign declaration",
                    "this foreign declaration has no `func` introducer",
                ));
            }
            let signature = self.parse_function_signature()?;

            if self.current_token_kind() == Some(&TokenKind::LeftBrace) {
                return Err(self.error_at_current(
                    "foreign function declarations cannot have a Lace body",
                    "replace this body with the required `;` terminator",
                ));
            }
            let terminator = self.expect_token_kind(
                TokenKind::Semicolon,
                "`;` after foreign function declaration",
            )?;
            let span = span_between(linkage.span(), terminator.span());

            Ok(ForeignFunctionDeclarationSyntax {
                span,
                linkage,
                signature,
                terminator,
            })
        })();

        self.context_stack.pop();
        result
    }

    /// Parses the fixed metadata pair before a foreign callable signature.
    ///
    /// Linkage metadata resembles a call argument list, but it is not an
    /// expression and cannot acquire runtime `String` semantics. A dedicated
    /// parser therefore preserves the exact tokens while giving missing,
    /// misspelled, and repeated `symbol:` arguments focused diagnostics.
    fn parse_foreign_linkage_clause(&mut self) -> Result<ForeignLinkageClauseSyntax, ParseError> {
        let foreign_token =
            self.expect_contextual_identifier("foreign", "the contextual `foreign` introducer")?;
        let left_parenthesis =
            self.expect_token_kind(TokenKind::LeftParenthesis, "`(` after `foreign`")?;
        let calling_convention_literal = self.parse_plain_linkage_string_literal(
            "a calling-convention string literal",
            "calling convention cannot use string interpolation",
            "write the calling convention as one plain string literal",
        )?;
        let comma = self.expect_token_kind(TokenKind::Comma, "`,` after calling convention")?;

        if !self.current_token_is_contextual_identifier("symbol") {
            return Err(self.error_at_current(
                "expected `symbol` in foreign linkage clause",
                "the external-symbol operand must use the exact `symbol:` label",
            ));
        }
        let symbol_label = self.consume_current_token()?;
        let colon = self.expect_token_kind(TokenKind::Colon, "`:` after `symbol`")?;
        let symbol_literal = self.parse_plain_linkage_string_literal(
            "a foreign-symbol string literal",
            "foreign symbol cannot use string interpolation",
            "write the external symbol as one plain string literal",
        )?;

        if self.current_token_kind() == Some(&TokenKind::Comma) {
            self.consume_current_token()?;
            if self.current_token_is_contextual_identifier("symbol") {
                return Err(self.error_at_current(
                    "duplicate `symbol:` argument in foreign linkage clause",
                    "the external symbol was already supplied before this argument",
                ));
            }
            return Err(self.error_at_current(
                "unexpected argument in foreign linkage clause",
                "the initial foreign clause accepts only linkage and `symbol:` operands",
            ));
        }

        let right_parenthesis = self.expect_token_kind(
            TokenKind::RightParenthesis,
            "`)` after foreign linkage clause",
        )?;
        let span = span_between(foreign_token.span(), right_parenthesis.span());

        Ok(ForeignLinkageClauseSyntax {
            span,
            foreign_token,
            left_parenthesis,
            calling_convention_literal,
            comma,
            symbol_label,
            colon,
            symbol_literal,
            right_parenthesis,
        })
    }

    /// Consumes one non-interpolated string token without interpreting it.
    ///
    /// Escape decoding belongs to semantic linkage validation. The parser only
    /// rejects an unescaped `\(` interpolation opener, because interpolation
    /// changes the source shape from static metadata into runtime construction.
    fn parse_plain_linkage_string_literal(
        &mut self,
        expected_description: &'static str,
        interpolation_message: &'static str,
        interpolation_label: &'static str,
    ) -> Result<SyntaxToken, ParseError> {
        let literal = self.expect_token_kind(TokenKind::StringLiteral, expected_description)?;
        if string_literal_contains_interpolation(literal.text()) {
            return Err(self.error_at_span(
                literal.span(),
                interpolation_message,
                interpolation_label,
            ));
        }
        Ok(literal)
    }

    /// Preserves one complete compiler-bound source claim.
    ///
    /// This parser recognizes structure only. In particular, it does not map
    /// the written role to a compiler operation and cannot establish that the
    /// surrounding source came from a trusted compiler-owned input domain.
    fn parse_kernel_declaration(&mut self) -> Result<KernelDeclarationSyntax, ParseError> {
        let kernel_token =
            self.expect_contextual_identifier("kernel", "the contextual `kernel` introducer")?;
        let left_parenthesis =
            self.expect_token_kind(TokenKind::LeftParenthesis, "`(` after `kernel`")?;
        let role = self.expect_user_defined_name("kernel role")?;
        let right_parenthesis =
            self.expect_token_kind(TokenKind::RightParenthesis, "`)` after kernel role")?;
        let prefix_span = span_between(kernel_token.span(), right_parenthesis.span());
        let prefix = KernelDeclarationPrefixSyntax {
            span: prefix_span,
            kernel_token,
            left_parenthesis,
            role,
            right_parenthesis,
        };

        let kind = if self.current_token_is_contextual_identifier("type") {
            KernelDeclarationKindSyntax::Type(Box::new(self.parse_kernel_type_declaration()?))
        } else if self.current_token_is_contextual_identifier("func") {
            KernelDeclarationKindSyntax::Function(Box::new(
                self.parse_kernel_function_declaration()?,
            ))
        } else {
            return Err(self.error_at_current(
                "expected a kernel declaration kind",
                "expected contextual `type` or `func` after this kernel prefix",
            ));
        };
        let span = span_between(prefix.span(), kind.span());

        Ok(KernelDeclarationSyntax { span, prefix, kind })
    }

    /// Parses the closed `type Name;` kernel-binding form.
    fn parse_kernel_type_declaration(&mut self) -> Result<KernelTypeDeclarationSyntax, ParseError> {
        let type_token =
            self.expect_contextual_identifier("type", "the contextual `type` declaration kind")?;
        let name = self.expect_user_defined_name("kernel type name")?;
        let terminator = self.expect_kernel_declaration_terminator()?;
        let span = span_between(type_token.span(), terminator.span());

        Ok(KernelTypeDeclarationSyntax {
            span,
            type_token,
            name,
            terminator,
        })
    }

    /// Parses the closed `func name(parameters) -> Result;` kernel form.
    fn parse_kernel_function_declaration(
        &mut self,
    ) -> Result<KernelFunctionDeclarationSyntax, ParseError> {
        let func_token =
            self.expect_contextual_identifier("func", "the contextual `func` declaration kind")?;
        let name = self.expect_user_defined_name("kernel function name")?;
        let parameters = self.parse_parameter_list()?;
        let return_type = self.parse_return_type_clause()?;
        let signature_span = span_between(func_token.span(), return_type.span());
        let signature = KernelFunctionSignatureSyntax {
            span: signature_span,
            func_token,
            name,
            parameters,
            return_type,
        };
        let terminator = self.expect_kernel_declaration_terminator()?;
        let span = span_between(signature.span(), terminator.span());

        Ok(KernelFunctionDeclarationSyntax {
            span,
            signature,
            terminator,
        })
    }

    /// Consumes the explicit terminator required by both kernel forms.
    ///
    /// Ordinary declaration/statement terminators may be inferred at a source
    /// boundary. Compiler-bound declarations instead require punctuation so a
    /// missing token cannot blur the end of a compiler-significant contract.
    fn expect_kernel_declaration_terminator(&mut self) -> Result<SyntaxToken, ParseError> {
        self.expect_token_kind(TokenKind::Semicolon, "`;` after kernel declaration")
    }

    /// Preserves one bodyless compiler-bound Core facility claim.
    ///
    /// This parser owns only the two closed source shapes. It intentionally
    /// accepts arbitrary identifier-shaped roles and names so role-aware
    /// semantic authentication can report contract mismatches at their exact
    /// tokens. In particular, a parsed claim does not establish that its input
    /// came from Core.
    fn parse_core_declaration(&mut self) -> Result<DeclarationSyntax, ParseError> {
        let core_token =
            self.expect_contextual_identifier("core", "the contextual `core` introducer")?;
        let left_parenthesis =
            self.expect_token_kind(TokenKind::LeftParenthesis, "`(` after `core`")?;
        let role = self.expect_user_defined_name("Core role")?;
        let right_parenthesis =
            self.expect_token_kind(TokenKind::RightParenthesis, "`)` after Core role")?;
        let prefix_span = span_between(core_token.span(), right_parenthesis.span());
        let prefix = CoreDeclarationPrefixSyntax {
            span: prefix_span,
            core_token,
            left_parenthesis,
            role,
            right_parenthesis,
        };

        if self.current_token_is_contextual_identifier("type") {
            return self
                .parse_core_type_declaration(prefix)
                .map(Box::new)
                .map(DeclarationSyntax::CoreType);
        }
        if self.current_token_is_contextual_identifier("func") {
            return self
                .parse_core_function_declaration(prefix)
                .map(Box::new)
                .map(DeclarationSyntax::CoreFunction);
        }
        Err(self.error_at_current(
            "expected a Core facility declaration kind",
            "expected contextual `type` or `func` after this Core prefix",
        ))
    }

    /// Parses a bodyless Core type claim after its shared prefix.
    fn parse_core_type_declaration(
        &mut self,
        prefix: CoreDeclarationPrefixSyntax,
    ) -> Result<CoreTypeDeclarationSyntax, ParseError> {
        let type_token =
            self.expect_contextual_identifier("type", "the contextual `type` declaration kind")?;
        let name = self.expect_user_defined_name("Core type name")?;
        let generic_parameters = if self.current_token_starts_with_opening_angle() {
            Some(self.parse_generic_parameter_clause()?)
        } else {
            None
        };
        let terminator =
            self.expect_token_kind(TokenKind::Semicolon, "`;` after Core type declaration")?;
        let type_span = span_between(type_token.span(), terminator.span());
        let type_claim = CoreTypeClaimSyntax {
            span: type_span,
            type_token,
            name,
            generic_parameters,
            terminator,
        };
        let span = span_between(prefix.span(), type_claim.span());

        Ok(CoreTypeDeclarationSyntax {
            span,
            prefix,
            type_claim,
        })
    }

    /// Parses a bodyless Core operation claim after its shared prefix.
    fn parse_core_function_declaration(
        &mut self,
        prefix: CoreDeclarationPrefixSyntax,
    ) -> Result<CoreFunctionDeclarationSyntax, ParseError> {
        let func_token =
            self.expect_contextual_identifier("func", "the contextual `func` declaration kind")?;
        let name = self.expect_user_defined_name("Core operation name")?;
        let parameters = self.parse_parameter_list()?;
        let return_type = self.parse_return_type_clause()?;
        let signature_span = span_between(func_token.span(), return_type.span());
        let signature = CoreFunctionSignatureSyntax {
            span: signature_span,
            func_token,
            name,
            parameters,
            return_type,
        };
        let terminator =
            self.expect_token_kind(TokenKind::Semicolon, "`;` after Core operation declaration")?;
        let span = span_between(prefix.span(), terminator.span());

        Ok(CoreFunctionDeclarationSyntax {
            span,
            prefix,
            signature,
            terminator,
        })
    }

    /// Preserves one complete compiler-bound target-facility claim.
    ///
    /// The parser deliberately knows only the shared shape. It does not map a
    /// role spelling such as `c_int` to target evidence, decide which role
    /// needs a generic binder, or authenticate the containing component.
    /// Keeping those judgments out of syntax prevents a copied declaration from
    /// acquiring authority merely because its tokens are well formed.
    fn parse_target_facility_declaration(
        &mut self,
    ) -> Result<TargetFacilityDeclarationSyntax, ParseError> {
        let target_token =
            self.expect_contextual_identifier("target", "the contextual `target` introducer")?;
        let left_parenthesis =
            self.expect_token_kind(TokenKind::LeftParenthesis, "`(` after `target`")?;
        let role = self.expect_user_defined_name("target-facility role")?;
        let right_parenthesis = self.expect_token_kind(
            TokenKind::RightParenthesis,
            "`)` after target-facility role",
        )?;
        let prefix_span = span_between(target_token.span(), right_parenthesis.span());
        let prefix = TargetFacilityDeclarationPrefixSyntax {
            span: prefix_span,
            target_token,
            left_parenthesis,
            role,
            right_parenthesis,
        };

        let kind = if self.current_token_is_contextual_identifier("type") {
            TargetFacilityDeclarationKindSyntax::Type(Box::new(
                self.parse_target_facility_type_declaration()?,
            ))
        } else if self.current_token_is_contextual_identifier("func") {
            TargetFacilityDeclarationKindSyntax::Function(Box::new(
                self.parse_target_facility_function_declaration()?,
            ))
        } else {
            return Err(self.error_at_current(
                "expected a target-facility declaration kind",
                "expected contextual `type` or `func` after this target prefix",
            ));
        };
        let span = span_between(prefix.span(), kind.span());

        Ok(TargetFacilityDeclarationSyntax { span, prefix, kind })
    }

    /// Parses a target-owned type claim and its optional constructor binder.
    ///
    /// This form is intentionally narrower than an ordinary generic
    /// declaration: only a type claim may write the shared generic-parameter
    /// clause, and no `where` clause or representation body follows it. Syntax
    /// still preserves arbitrary binder contents so role-aware semantic
    /// authentication can diagnose an incorrect arity or annotation precisely.
    fn parse_target_facility_type_declaration(
        &mut self,
    ) -> Result<TargetFacilityTypeDeclarationSyntax, ParseError> {
        let type_token =
            self.expect_contextual_identifier("type", "the contextual `type` declaration kind")?;
        let name = self.expect_user_defined_name("target-facility type name")?;
        let generic_parameters = if self.current_token_starts_with_opening_angle() {
            Some(self.parse_generic_parameter_clause()?)
        } else {
            None
        };
        let terminator = self.expect_target_facility_declaration_terminator()?;
        let span = span_between(type_token.span(), terminator.span());

        Ok(TargetFacilityTypeDeclarationSyntax {
            span,
            type_token,
            name,
            generic_parameters,
            terminator,
        })
    }

    /// Parses the closed `func name<...>(parameters) -> Result;` target-operation form.
    fn parse_target_facility_function_declaration(
        &mut self,
    ) -> Result<TargetFacilityFunctionDeclarationSyntax, ParseError> {
        let func_token =
            self.expect_contextual_identifier("func", "the contextual `func` declaration kind")?;
        let name = self.expect_user_defined_name("target-operation name")?;
        let generic_parameters = if self.current_token_starts_with_opening_angle() {
            Some(self.parse_generic_parameter_clause()?)
        } else {
            None
        };
        let parameters = self.parse_parameter_list()?;
        let return_type = self.parse_return_type_clause()?;
        let signature_span = span_between(func_token.span(), return_type.span());
        let signature = TargetFacilityFunctionSignatureSyntax {
            span: signature_span,
            func_token,
            name,
            generic_parameters,
            parameters,
            return_type,
        };
        let terminator = self.expect_target_facility_declaration_terminator()?;
        let span = span_between(signature.span(), terminator.span());

        Ok(TargetFacilityFunctionDeclarationSyntax {
            span,
            signature,
            terminator,
        })
    }

    /// Consumes the explicit terminator required by target-facility forms.
    ///
    /// Unlike ordinary declarations, these internal compiler contracts do not
    /// infer a terminator at a line boundary. Punctuation keeps malformed
    /// compiler-component source from blurring into the next declaration.
    fn expect_target_facility_declaration_terminator(&mut self) -> Result<SyntaxToken, ParseError> {
        self.expect_token_kind(
            TokenKind::Semicolon,
            "`;` after target-facility declaration",
        )
    }

    fn parse_declaration(&mut self) -> Result<DeclarationSyntax, ParseError> {
        if self.current_token_is_contextual_identifier("import") {
            return Err(self.get_import_declaration_outside_module_error());
        }
        if self.current_token_is_contextual_identifier("foreign") {
            return Err(self.get_foreign_declaration_outside_module_error());
        }
        if self.current_token_kind() == Some(&TokenKind::ScrapReference) {
            return self
                .parse_scrap_reference()
                .map(DeclarationSyntax::ScrapReference);
        }

        if matches!(
            self.current_token_text(),
            Some("infix" | "prefix" | "postfix")
        ) {
            return self.parse_fixity_modified_declaration();
        }

        // `unsafe` remains contextual: declaration grammar claims it only as
        // the modifier of the shared function-signature form. Once source has
        // placed it at a declaration boundary, a different successor is a
        // malformed modifier rather than an unrelated declaration spelling.
        if self.current_token_is_contextual_identifier("unsafe") {
            if self.next_token_is_contextual_identifier("func") {
                return self
                    .parse_function_declaration()
                    .map(Box::new)
                    .map(DeclarationSyntax::Function);
            }
            self.consume_current_token()?;
            return Err(self.error_at_current(
                "expected `func` after `unsafe`",
                "this unsafe declaration has no `func` introducer",
            ));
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
            SyntaxConstruct::EnumDeclaration => self
                .parse_enum_declaration()
                .map(Box::new)
                .map(DeclarationSyntax::Enum),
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
            SyntaxConstruct::PrecedenceGroupDeclaration => self
                .parse_precedence_group_declaration()
                .map(Box::new)
                .map(DeclarationSyntax::PrecedenceGroup),
            SyntaxConstruct::StructDeclaration => self
                .parse_struct_declaration()
                .map(Box::new)
                .map(DeclarationSyntax::Struct),
            SyntaxConstruct::BindingStatement
            | SyntaxConstruct::IfStatement
            | SyntaxConstruct::MatchStatement
            | SyntaxConstruct::ReturnStatement
            | SyntaxConstruct::WhileStatement => {
                unreachable!("statements are not declarations")
            }
        }
    }

    /// Parses a declaration whose first token is a contextual fixity word.
    ///
    /// Only the exact `infix operator` and `infix func` heads enter the selected
    /// syntax subset. Prefix and postfix heads receive explicit deferral
    /// diagnostics, while any other second token is diagnosed as a malformed
    /// head. The words remain ordinary identifiers in positions that have not
    /// already selected declaration grammar.
    fn parse_fixity_modified_declaration(&mut self) -> Result<DeclarationSyntax, ParseError> {
        let fixity = self
            .current_token_text()
            .expect("fixity-modified lookahead starts on an identifier")
            .to_owned();
        let begins_operator = self.next_token_is_contextual_identifier("operator");
        let begins_function = self.next_token_is_contextual_identifier("func");

        if fixity != "infix" && (begins_operator || begins_function) {
            let construct = if begins_operator {
                "operator declarations"
            } else {
                "operator functions"
            };
            let role = if begins_operator {
                "declaration"
            } else {
                "function"
            };
            return Err(self.error_at_current(
                format!("{fixity} {construct} are not implemented yet"),
                format!("this {role} has {fixity} fixity"),
            ));
        }

        if begins_operator {
            return self
                .parse_infix_operator_declaration()
                .map(Box::new)
                .map(DeclarationSyntax::Operator);
        }
        if begins_function {
            return self
                .parse_function_declaration()
                .map(Box::new)
                .map(DeclarationSyntax::Function);
        }

        self.consume_current_token()?;
        Err(self.error_at_current(
            "expected `operator` or `func` after fixity modifier",
            "this token cannot complete a fixity-modified declaration head",
        ))
    }

    /// Parses the selected source-exact infix operator metadata form.
    fn parse_infix_operator_declaration(
        &mut self,
    ) -> Result<InfixOperatorDeclarationSyntax, ParseError> {
        self.context_stack
            .push("while parsing an infix operator declaration");

        let result = (|| {
            let infix_token = self.expect_contextual_identifier("infix", "`infix`")?;
            let operator_token = self.expect_contextual_identifier("operator", "`operator`")?;
            let symbol = self.expect_token_kind(TokenKind::Operator, "operator symbol")?;
            let colon = self.expect_token_kind(TokenKind::Colon, "`:` after operator symbol")?;
            let precedence_group_name = self.expect_user_defined_name("precedence-group name")?;
            let terminator = self.parse_declaration_terminator()?;
            let end_span = terminator
                .semicolon()
                .map_or_else(|| precedence_group_name.span(), SyntaxToken::span);

            Ok(InfixOperatorDeclarationSyntax {
                span: span_between(infix_token.span(), end_span),
                infix_token,
                operator_token,
                symbol,
                colon,
                precedence_group_name,
                terminator,
            })
        })();

        self.context_stack.pop();
        result
    }

    /// Parses one named precedence group without assigning graph meaning.
    fn parse_precedence_group_declaration(
        &mut self,
    ) -> Result<PrecedenceGroupDeclarationSyntax, ParseError> {
        self.context_stack
            .push("while parsing a precedence-group declaration");

        let result = (|| {
            let precedence_token =
                self.expect_contextual_identifier("precedence", "`precedence`")?;
            let name = self.expect_user_defined_name("precedence-group name")?;
            let body = self.parse_precedence_group_body()?;
            let span = span_between(precedence_token.span(), body.span());

            Ok(PrecedenceGroupDeclarationSyntax {
                span,
                precedence_token,
                name,
                body,
            })
        })();

        self.context_stack.pop();
        result
    }

    /// Parses the ordered source clauses inside one precedence-group body.
    fn parse_precedence_group_body(&mut self) -> Result<PrecedenceGroupBodySyntax, ParseError> {
        let left_brace = self.expect_token_kind(TokenKind::LeftBrace, "`{`")?;
        let mut clauses = Vec::new();

        while !self.is_at_end() && self.current_token_kind() != Some(&TokenKind::RightBrace) {
            clauses.push(self.parse_precedence_group_clause()?);
        }

        let right_brace = self.expect_token_kind(TokenKind::RightBrace, "`}`")?;
        let span = span_between(left_brace.span(), right_brace.span());
        Ok(PrecedenceGroupBodySyntax {
            span,
            left_brace,
            clauses,
            right_brace,
        })
    }

    /// Selects a typed precedence clause from its exact contextual introducer.
    fn parse_precedence_group_clause(&mut self) -> Result<PrecedenceGroupClauseSyntax, ParseError> {
        match self.current_token_text() {
            Some("higher_than") => self
                .parse_precedence_relation_clause()
                .map(PrecedenceGroupClauseSyntax::HigherThan),
            Some("lower_than") => self
                .parse_precedence_relation_clause()
                .map(PrecedenceGroupClauseSyntax::LowerThan),
            Some("associativity") => self
                .parse_precedence_associativity_clause()
                .map(PrecedenceGroupClauseSyntax::Associativity),
            _ => Err(self.error_at_current(
                "expected a precedence-group clause",
                "expected `higher_than`, `lower_than`, or `associativity` here",
            )),
        }
    }

    /// Parses one nonempty comma-separated precedence relation list.
    fn parse_precedence_relation_clause(
        &mut self,
    ) -> Result<PrecedenceRelationClauseSyntax, ParseError> {
        let relation_token = self.consume_current_token()?;
        let colon = self.expect_token_kind(TokenKind::Colon, "`:` after precedence relation")?;
        let mut group_names = vec![self.expect_user_defined_name("precedence-group name")?];
        let mut comma_tokens = Vec::new();

        while self.current_token_kind() == Some(&TokenKind::Comma) {
            comma_tokens.push(self.consume_current_token()?);
            group_names.push(self.expect_user_defined_name("precedence-group name after comma")?);
        }

        let terminator = self.parse_precedence_clause_terminator()?;
        let last_name = group_names
            .last()
            .expect("a parsed precedence relation has at least one name");
        let end_span = terminator
            .semicolon()
            .map_or_else(|| last_name.span(), SyntaxToken::span);
        Ok(PrecedenceRelationClauseSyntax {
            span: span_between(relation_token.span(), end_span),
            relation_token,
            colon,
            group_names,
            comma_tokens,
            terminator,
        })
    }

    /// Parses one grammatically closed associativity clause.
    fn parse_precedence_associativity_clause(
        &mut self,
    ) -> Result<PrecedenceAssociativityClauseSyntax, ParseError> {
        let associativity_token =
            self.expect_contextual_identifier("associativity", "`associativity`")?;
        let colon = self.expect_token_kind(TokenKind::Colon, "`:` after `associativity`")?;
        let value = match self.current_token_text() {
            Some("left") => PrecedenceAssociativitySyntax::Left(self.consume_current_token()?),
            Some("right") => PrecedenceAssociativitySyntax::Right(self.consume_current_token()?),
            Some("none") => PrecedenceAssociativitySyntax::None(self.consume_current_token()?),
            _ => {
                return Err(self.error_at_current(
                    "expected a precedence associativity",
                    "expected `left`, `right`, or `none` here",
                ));
            }
        };
        let terminator = self.parse_precedence_clause_terminator()?;
        let end_span = terminator
            .semicolon()
            .map_or_else(|| value.token().span(), SyntaxToken::span);

        Ok(PrecedenceAssociativityClauseSyntax {
            span: span_between(associativity_token.span(), end_span),
            associativity_token,
            colon,
            value,
            terminator,
        })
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
                BodylessFormTerminatorSyntax::Semicolon(semicolon) => semicolon.span(),
                BodylessFormTerminatorSyntax::Implicit => value.span(),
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

    /// Parses one nominal struct declaration and its optional telescope.
    ///
    /// Header diagnostics are issued before body parsing so reserved future
    /// clauses cannot be mistaken for a missing brace. The dedicated body
    /// parser then admits only stored fields and literate references that will
    /// contribute more stored fields in resolver order.
    ///
    fn parse_struct_declaration(&mut self) -> Result<StructDeclarationSyntax, ParseError> {
        self.context_stack
            .push("while parsing a struct declaration");

        let result = (|| {
            let struct_token = self.expect_contextual_identifier("struct", "`struct`")?;
            let name = self.expect_user_defined_name("struct name")?;
            let generic_parameters = if self.current_token_starts_with_opening_angle() {
                Some(self.parse_generic_parameter_clause()?)
            } else {
                None
            };
            if self.current_token_kind() == Some(&TokenKind::Colon) {
                return Err(self.error_at_current(
                    "struct conformance lists are not implemented yet",
                    "express conformance with a separate `implement` declaration",
                ));
            }

            let body = self.parse_struct_body()?;
            let span = span_between(struct_token.span(), body.span());

            Ok(StructDeclarationSyntax {
                span,
                struct_token,
                name,
                generic_parameters,
                body,
            })
        })();

        self.context_stack.pop();
        result
    }

    /// Parses one nominal closed-sum declaration.
    ///
    /// Generic parameter syntax remains source-faithful even though semantic
    /// analysis owns admission of the first executable subset. The body uses a
    /// dedicated grammar so its ordered cases and nested literate references
    /// cannot be confused with associated declarations.
    fn parse_enum_declaration(&mut self) -> Result<EnumDeclarationSyntax, ParseError> {
        self.context_stack.push("while parsing an enum declaration");

        let result = (|| {
            let enum_token = self.expect_contextual_identifier("enum", "`enum`")?;
            let name = self.expect_user_defined_name("enum name")?;
            let generic_parameters = if self.current_token_starts_with_opening_angle() {
                Some(self.parse_generic_parameter_clause()?)
            } else {
                None
            };

            let body = self.parse_enum_body()?;
            let span = span_between(enum_token.span(), body.span());

            Ok(EnumDeclarationSyntax {
                span,
                enum_token,
                name,
                generic_parameters,
                body,
            })
        })();

        self.context_stack.pop();
        result
    }

    /// Parses the closed, source-ordered body of one enum declaration.
    fn parse_enum_body(&mut self) -> Result<EnumBodySyntax, ParseError> {
        let left_brace = self.expect_token_kind(TokenKind::LeftBrace, "`{` after enum name")?;
        let mut elements = Vec::new();

        while !self.is_at_end() && self.current_token_kind() != Some(&TokenKind::RightBrace) {
            elements.push(self.parse_enum_body_element()?);
        }

        let right_brace = self.expect_token_kind(TokenKind::RightBrace, "`}` after enum cases")?;
        let span = span_between(left_brace.span(), right_brace.span());

        Ok(EnumBodySyntax {
            span,
            left_brace,
            elements,
            right_brace,
        })
    }

    /// Parses one case or nested case-position scrap reference.
    fn parse_enum_body_element(&mut self) -> Result<EnumBodyElementSyntax, ParseError> {
        if self.current_token_kind() == Some(&TokenKind::ScrapReference) {
            return self
                .parse_scrap_reference()
                .map(EnumBodyElementSyntax::ScrapReference);
        }
        if self.current_token_is_contextual_identifier("case") {
            return self
                .parse_enum_case_declaration()
                .map(Box::new)
                .map(EnumBodyElementSyntax::Case);
        }

        Err(self.error_at_current(
            "expected an enum case or enum-body scrap reference",
            "an enum body contains only `case` declarations",
        ))
    }

    /// Parses one case occurrence and its optional ordered payload clause.
    fn parse_enum_case_declaration(&mut self) -> Result<EnumCaseDeclarationSyntax, ParseError> {
        let case_token = self.expect_contextual_identifier("case", "`case`")?;
        let name = self.expect_user_defined_name("enum case name")?;
        let payload = if self.current_token_kind() == Some(&TokenKind::LeftParenthesis)
            && !self.current_token_starts_line()
        {
            Some(self.parse_enum_case_payload_list()?)
        } else {
            None
        };
        let terminator = self.parse_declaration_terminator()?;
        let declaration_end = payload
            .as_ref()
            .map_or_else(|| name.span(), EnumCasePayloadListSyntax::span);
        let end_span = terminator
            .semicolon()
            .map_or(declaration_end, SyntaxToken::span);

        Ok(EnumCaseDeclarationSyntax {
            span: span_between(case_token.span(), end_span),
            case_token,
            name,
            payload,
            terminator,
        })
    }

    /// Parses payload slots without borrowing function-parameter name meaning.
    ///
    /// `label: Type` uses its sole identifier as the external construction
    /// label. `_:` explicitly opts out, while bare `Type` is the concise
    /// unlabeled form. A second word before `:` cannot have semantic meaning
    /// because an enum case owns no body scope, so reject it in syntax rather
    /// than preserving a misleading internal-name-shaped token.
    fn parse_enum_case_payload_list(&mut self) -> Result<EnumCasePayloadListSyntax, ParseError> {
        let left_parenthesis =
            self.expect_token_kind(TokenKind::LeftParenthesis, "opening payload parenthesis")?;
        let mut slots = Vec::new();
        let mut comma_tokens = Vec::new();

        if self.current_token_kind() != Some(&TokenKind::RightParenthesis) {
            loop {
                slots.push(self.parse_enum_case_payload_slot()?);
                if self.current_token_kind() != Some(&TokenKind::Comma) {
                    break;
                }
                comma_tokens.push(self.consume_current_token()?);
            }
        } else {
            return Err(self.error_at_current(
                "empty enum payload clauses are not allowed",
                "omit these parentheses for a payload-free case",
            ));
        }

        let right_parenthesis =
            self.expect_token_kind(TokenKind::RightParenthesis, "closing payload parenthesis")?;
        let span = span_between(left_parenthesis.span(), right_parenthesis.span());
        Ok(EnumCasePayloadListSyntax {
            span,
            left_parenthesis,
            slots,
            comma_tokens,
            right_parenthesis,
        })
    }

    /// Parses one label/type pair or one bare payload type.
    fn parse_enum_case_payload_slot(&mut self) -> Result<EnumCasePayloadSlotSyntax, ParseError> {
        let mut two_name_probe = self.clone();
        let first = two_name_probe.consume_current_token();
        let second = two_name_probe.consume_current_token();
        if let (Ok(first), Ok(second), Some(TokenKind::Colon)) =
            (first, second, two_name_probe.current_token_kind())
        {
            if first.kind() == &TokenKind::Identifier && second.kind() == &TokenKind::Identifier {
                return Err(self.error_at_span(
                    second.span(),
                    "enum payload slots do not declare internal names",
                    "write `label: Type` or omit the label and write only `Type`",
                ));
            }
            if first.kind() == &TokenKind::Identifier && second.kind() == &TokenKind::Wildcard {
                return Err(self.error_at_span(
                    second.span(),
                    "enum payload slots do not accept a second name",
                    "write `label: Type`, `_: Type`, or bare `Type`",
                ));
            }
        }

        let label_clause = if self.current_token_kind() == Some(&TokenKind::Identifier)
            && self.next_token_kind() == Some(&TokenKind::Colon)
        {
            Some(EnumCasePayloadLabelClauseSyntax::External(
                self.parse_external_label_clause()?,
            ))
        } else if self.current_token_kind() == Some(&TokenKind::Wildcard)
            && self.next_token_kind() == Some(&TokenKind::Colon)
        {
            let wildcard = self.consume_current_token()?;
            let colon =
                self.expect_token_kind(TokenKind::Colon, "`:` after explicit payload `_`")?;
            Some(EnumCasePayloadLabelClauseSyntax::ExplicitlyUnlabeled {
                span: span_between(wildcard.span(), colon.span()),
                wildcard,
                colon,
            })
        } else {
            None
        };
        if !self.current_token_can_start_primary_expression() {
            return Err(self.error_at_current(
                "expected an enum payload type",
                "this payload slot has no type expression",
            ));
        }
        let type_expression = self.parse_expression()?;
        let span = label_clause.as_ref().map_or_else(
            || type_expression.span(),
            |clause| span_between(clause.span(), type_expression.span()),
        );

        Ok(EnumCasePayloadSlotSyntax {
            span,
            label_clause,
            type_expression,
        })
    }

    /// Parses one brace-delimited ordered stored-field sequence.
    ///
    fn parse_struct_body(&mut self) -> Result<StructBodySyntax, ParseError> {
        let left_brace = self.expect_token_kind(TokenKind::LeftBrace, "`{` after struct name")?;
        let mut elements = Vec::new();

        while !self.is_at_end() && self.current_token_kind() != Some(&TokenKind::RightBrace) {
            elements.push(self.parse_struct_body_element()?);
        }

        let right_brace =
            self.expect_token_kind(TokenKind::RightBrace, "`}` after struct fields")?;
        let span = span_between(left_brace.span(), right_brace.span());

        Ok(StructBodySyntax {
            span,
            left_brace,
            elements,
            right_brace,
        })
    }

    /// Parses one stored field or nested field-position scrap reference.
    ///
    fn parse_struct_body_element(&mut self) -> Result<StructBodyElementSyntax, ParseError> {
        if self.current_token_is_contextual_identifier("import") {
            return Err(self.get_import_declaration_outside_module_error());
        }
        if self.current_token_is_contextual_identifier("foreign") {
            return Err(self.get_foreign_declaration_outside_module_error());
        }
        if self.current_token_kind() == Some(&TokenKind::ScrapReference) {
            return self
                .parse_scrap_reference()
                .map(StructBodyElementSyntax::ScrapReference);
        }
        if matches!(self.current_token_text(), Some("let" | "var")) {
            return self
                .parse_stored_field_declaration()
                .map(Box::new)
                .map(StructBodyElementSyntax::StoredField);
        }
        if matches!(self.current_token_text(), Some("public" | "private"))
            && (self.next_token_is_contextual_identifier("let")
                || self.next_token_is_contextual_identifier("var"))
        {
            return Err(self.error_at_current(
                "stored-field access modifiers are not implemented yet",
                "field visibility follows the literate definition that contributes the field",
            ));
        }

        Err(self.error_at_current(
            "expected a stored field or struct-body scrap reference",
            "associated declarations belong in an `implement` block",
        ))
    }

    /// Parses one explicitly typed field with no default expression.
    ///
    fn parse_stored_field_declaration(
        &mut self,
    ) -> Result<StoredFieldDeclarationSyntax, ParseError> {
        let introducer_token = self.expect_token_kind(TokenKind::Identifier, "field introducer")?;
        let introducer = match introducer_token.text() {
            "let" => StoredFieldIntroducerSyntax::Let(introducer_token),
            "var" => StoredFieldIntroducerSyntax::Var(introducer_token),
            _ => unreachable!("only selected field introducers reach field parsing"),
        };
        let name = self.expect_user_defined_name("stored-field name")?;
        if self.current_token_kind() != Some(&TokenKind::Colon) {
            return Err(self.error_at_current(
                "expected `:` after stored-field name",
                "every stored field requires an explicit type annotation",
            ));
        }
        let colon = self.consume_current_token()?;
        let expression = self.parse_expression()?;
        let annotation = ColonAnnotationSyntax {
            span: span_between(colon.span(), expression.span()),
            colon,
            expression,
        };

        if self.current_token_kind() == Some(&TokenKind::Equals) {
            return Err(self.error_at_current(
                "stored-field default values are not implemented yet",
                "the initial struct subset initializes every field through its memberwise constructor",
            ));
        }

        let terminator = self.parse_struct_field_terminator()?;
        let end_span = terminator
            .semicolon()
            .map_or_else(|| annotation.span(), SyntaxToken::span);
        let span = span_between(introducer.span(), end_span);

        Ok(StoredFieldDeclarationSyntax {
            span,
            introducer,
            name,
            annotation,
            terminator,
        })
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
        let unsafe_token = if self.current_token_is_contextual_identifier("unsafe") {
            Some(self.consume_current_token()?)
        } else {
            None
        };
        let fixity_modifier = if self.current_token_is_contextual_identifier("infix") {
            Some(self.consume_current_token()?)
        } else {
            None
        };
        let func_token = self.expect_contextual_identifier("func", "`func`")?;
        let name = if fixity_modifier.is_some() {
            self.consume_operator_function_name()?
        } else {
            self.expect_user_defined_name("function name")?
        };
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
        let start_span = unsafe_token.as_ref().map_or_else(
            || {
                fixity_modifier
                    .as_ref()
                    .map_or_else(|| func_token.span(), SyntaxToken::span)
            },
            SyntaxToken::span,
        );
        let span = span_between(start_span, end_span);

        Ok(FunctionSignatureSyntax {
            span,
            unsafe_token,
            fixity_modifier,
            func_token,
            name,
            generic_parameters,
            parameters,
            return_type,
            where_clause,
        })
    }

    /// Consumes the symbolic name of an infix function signature.
    ///
    /// Maximal-munch lexing combines an operator with an adjacent generic
    /// opener, so `+<T>` begins with one `+<` token. When the following lexical
    /// token can begin or close a generic parameter clause, this operation
    /// returns the operator prefix and leaves the final `<` as an exact pending
    /// fragment. A spelling such as `<<(` has no such generic evidence and
    /// therefore remains the complete `<<` operator name.
    fn consume_operator_function_name(&mut self) -> Result<SyntaxToken, ParseError> {
        let token = self.expect_token_kind(TokenKind::Operator, "operator function name")?;
        let followed_by_generic_content = self.current_token_kind() == Some(&TokenKind::Identifier)
            || self.current_token_starts_with_closing_angle();
        if token.text().len() == 1 || !token.text().ends_with('<') || !followed_by_generic_content {
            return Ok(token);
        }

        let split_offset = token.text().len() - 1;
        let split_position = BytePosition::new(token.span().start().offset() + split_offset);
        let name_span = Span::new(
            token.span().source_id(),
            token.span().start(),
            split_position,
        )
        .expect("an operator-name prefix should form a valid source span");
        let opener_span = Span::new(token.span().source_id(), split_position, token.span().end())
            .expect("a trailing generic opener should form a valid source span");
        let name = SyntaxToken {
            origin: SyntaxTokenOrigin {
                lexical_token_index: token.origin.lexical_token_index,
                fragment_start: token.origin.fragment_start,
                fragment_end: token.origin.fragment_end - 1,
            },
            kind: TokenKind::Operator,
            text: token.text[..split_offset].to_owned(),
            span: name_span,
        };
        self.pending_token_fragment = Some(SyntaxToken {
            origin: SyntaxTokenOrigin {
                lexical_token_index: token.origin.lexical_token_index,
                fragment_start: token.origin.fragment_end - 1,
                fragment_end: token.origin.fragment_end,
            },
            kind: TokenKind::Operator,
            text: "<".to_owned(),
            span: opener_span,
        });

        Ok(name)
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
            if self.current_token_is_contextual_identifier("foreign") {
                return Err(self.get_foreign_declaration_outside_module_error());
            }
            if matches!(self.current_token_text(), Some("prefix" | "postfix"))
                && self.next_token_is_contextual_identifier("func")
            {
                let fixity = self
                    .current_token_text()
                    .expect("operator-function lookahead starts on its modifier");
                return Err(self.error_at_current(
                    format!("{fixity} operator functions are not implemented yet"),
                    format!("this function has {fixity} fixity"),
                ));
            }

            let begins_plain_function = self.current_token_is_contextual_identifier("func");
            let begins_infix_function = self.current_token_is_contextual_identifier("infix")
                && self.next_token_is_contextual_identifier("func");
            let begins_unsafe_function = self.current_token_is_contextual_identifier("unsafe")
                && self.next_token_is_contextual_identifier("func");
            if self.current_token_is_contextual_identifier("unsafe") && !begins_unsafe_function {
                self.consume_current_token()?;
                return Err(self.error_at_current(
                    "expected `func` after `unsafe`",
                    "this unsafe requirement has no `func` introducer",
                ));
            }
            if !begins_plain_function && !begins_infix_function && !begins_unsafe_function {
                return Err(self.error_at_current(
                    "expected an interface requirement",
                    "expected a bodyless `func`, `unsafe func`, or `infix func` requirement",
                ));
            }

            let signature = self.parse_function_signature()?;
            let terminator = self.parse_interface_requirement_terminator()?;
            let end_span = match &terminator {
                BodylessFormTerminatorSyntax::Semicolon(semicolon) => semicolon.span(),
                BodylessFormTerminatorSyntax::Implicit => signature.span(),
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
        if self.current_token_kind() == Some(&TokenKind::Wildcard)
            && self.next_token_kind() == Some(&TokenKind::Identifier)
        {
            return Err(self.error_at_current(
                "`_` cannot be used as an external argument label",
                "omit the external label by writing only the internal parameter name",
            ));
        }

        // The two-name form is structurally unambiguous. Its first word belongs
        // to the label-only namespace, so consume it without applying the
        // reserved-literal restrictions that govern the internal binding.
        //
        let external_label = if self.current_token_kind() == Some(&TokenKind::Identifier)
            && self.next_token_kind() == Some(&TokenKind::Identifier)
        {
            Some(self.consume_current_token()?)
        } else {
            None
        };
        let internal_name = self.expect_user_defined_name("parameter name")?;
        let (passing_mode, annotation) = if self.current_token_kind() == Some(&TokenKind::Colon) {
            let colon = self.consume_current_token()?;
            let passing_mode = self.parse_optional_passing_mode()?;
            if passing_mode.is_some() && !self.current_token_can_start_primary_expression() {
                return Err(self.error_at_current(
                    "expected a parameter type after `inout`",
                    "this passing mode has no parameter type",
                ));
            }
            let type_expression = self.parse_expression()?;
            let span = span_between(colon.span(), type_expression.span());
            (
                passing_mode,
                Some(ColonAnnotationSyntax {
                    span,
                    colon,
                    expression: type_expression,
                }),
            )
        } else if internal_name.text() == "this" {
            (None, None)
        } else {
            return Err(self.error_at_current(
                "expected `:` after parameter name",
                "only the contextual `this` parameter may omit its annotation",
            ));
        };
        let end_span = annotation
            .as_ref()
            .map_or_else(|| internal_name.span(), ColonAnnotationSyntax::span);
        let start_span = external_label
            .as_ref()
            .map_or_else(|| internal_name.span(), SyntaxToken::span);
        let span = span_between(start_span, end_span);

        Ok(ParameterSyntax {
            span,
            external_label,
            internal_name,
            passing_mode,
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
        if self.current_tokens_begin_import_declaration_shape() {
            return Err(self.get_import_declaration_outside_module_error());
        }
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
                SyntaxConstruct::MatchStatement => self
                    .parse_match_statement()
                    .map(Box::new)
                    .map(StatementSyntax::Match),
                SyntaxConstruct::WhileStatement => self
                    .parse_while_statement()
                    .map(Box::new)
                    .map(StatementSyntax::While),
                SyntaxConstruct::ReturnStatement => {
                    self.parse_return_statement().map(StatementSyntax::Return)
                }
                SyntaxConstruct::AliasDeclaration
                | SyntaxConstruct::EnumDeclaration
                | SyntaxConstruct::FunctionDeclaration
                | SyntaxConstruct::InterfaceDeclaration
                | SyntaxConstruct::ImplementationDeclaration
                | SyntaxConstruct::PrecedenceGroupDeclaration
                | SyntaxConstruct::StructDeclaration => {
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
            if self.current_token_kind() == Some(&TokenKind::Equals) {
                return Err(self.error_at_current(
                    "expected an assignment destination",
                    "this `=` has no left-hand-side expression",
                ));
            }
            return Err(self.error_at_current(
                "expected a statement",
                "this token cannot start a statement",
            ));
        }

        self.parse_expression_or_assignment_statement()
    }

    /// Parses the shared expression prefix before classifying a statement.
    ///
    /// `=` is a punctuation token rather than an expression operator, so the
    /// ordinary expression parser stops immediately before it. That natural
    /// boundary lets this routine parse the destination exactly once and then
    /// choose assignment or ordinary expression-statement syntax without
    /// backtracking or an lvalue grammar.
    fn parse_expression_or_assignment_statement(&mut self) -> Result<StatementSyntax, ParseError> {
        let first_expression = self.parse_expression()?;
        if self.current_token_kind() == Some(&TokenKind::Equals) {
            let equals = self.consume_current_token()?;
            if !self.current_token_can_start_primary_expression() {
                return Err(self.error_at_span(
                    equals.span(),
                    "expected an assignment value",
                    "this `=` has no right-hand-side expression",
                ));
            }
            let value = self.parse_expression()?;
            if self.current_token_kind() == Some(&TokenKind::Equals) {
                return Err(self.error_at_current(
                    "chained assignment is not allowed",
                    "assignment is a statement and cannot be used as a value",
                ));
            }
            let terminator = self.parse_statement_terminator()?;
            let end_span = match &terminator {
                StatementTerminatorSyntax::Semicolon(semicolon) => semicolon.span(),
                StatementTerminatorSyntax::Implicit => value.span(),
            };
            return Ok(StatementSyntax::Assignment(Box::new(
                AssignmentStatementSyntax {
                    span: span_between(first_expression.span(), end_span),
                    destination: first_expression,
                    equals,
                    value,
                    terminator,
                },
            )));
        }

        let terminator = self.parse_statement_terminator()?;
        let end_span = match &terminator {
            StatementTerminatorSyntax::Semicolon(semicolon) => semicolon.span(),
            StatementTerminatorSyntax::Implicit => first_expression.span(),
        };
        let span = span_between(first_expression.span(), end_span);

        Ok(StatementSyntax::Expression(ExpressionStatementSyntax {
            span,
            expression: first_expression,
            terminator,
        }))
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
            let condition = self.parse_statement_condition(StatementConditionHead::If)?;
            let then_block = self.parse_required_statement_block(
                "expected a block after conditional condition",
                "expected `{` to begin the conditional body",
            )?;
            let mut else_if_clauses = Vec::new();
            let mut else_clause = None;

            while self.current_else_belongs_to_conditional_chain() {
                let else_token = self.consume_current_token()?;
                if self.current_token_is_contextual_identifier("if") {
                    let repeated_if_token = self.consume_current_token()?;
                    let condition =
                        self.parse_statement_condition(StatementConditionHead::ElseIf)?;
                    let body = self.parse_required_statement_block(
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

                let body = self.parse_required_statement_block(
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

    /// Parses one statement-position match and its source-ordered arms.
    ///
    /// Arm boundaries are recognized with the same head parser used for the
    /// committed syntax. This keeps contextual names such as `case()` usable
    /// inside an arm body while still making a complete `case pattern:` head a
    /// structural delimiter.
    fn parse_match_statement(&mut self) -> Result<MatchStatementSyntax, ParseError> {
        self.context_stack
            .push("while parsing a statement-position match");

        let result = (|| {
            let match_token = self.expect_contextual_identifier("match", "`match`")?;
            if !self.current_token_can_start_primary_expression() {
                return Err(self.error_at_current(
                    "expected a scrutinee after `match`",
                    "this match has no scrutinee expression",
                ));
            }
            let scrutinee = self.parse_expression()?;
            let left_brace =
                self.expect_token_kind(TokenKind::LeftBrace, "`{` after match scrutinee")?;
            let mut arms = Vec::new();

            while !self.is_at_end() && self.current_token_kind() != Some(&TokenKind::RightBrace) {
                if self.current_token_kind() == Some(&TokenKind::ScrapReference) {
                    return Err(self.error_at_current(
                        "match-arm scraps are not implemented yet",
                        "write match arms directly in this initial subset",
                    ));
                }
                arms.push(self.parse_match_statement_arm()?);
            }

            let right_brace =
                self.expect_token_kind(TokenKind::RightBrace, "`}` after match arms")?;
            Ok(MatchStatementSyntax {
                span: span_between(match_token.span(), right_brace.span()),
                match_token,
                scrutinee,
                left_brace,
                arms,
                right_brace,
            })
        })();

        self.context_stack.pop();
        result
    }

    /// Parses one pattern label followed by a non-empty statement sequence.
    fn parse_match_statement_arm(&mut self) -> Result<MatchArmSyntax, ParseError> {
        let head = self.parse_match_arm_head()?;
        let mut statements = Vec::new();
        let body_start = self.cursor;

        while !self.is_at_end()
            && self.current_token_kind() != Some(&TokenKind::RightBrace)
            && !self.current_tokens_begin_match_arm_head()
        {
            statements.push(self.parse_statement()?);
        }

        if statements.is_empty() {
            if !self.current_tokens_begin_match_arm_head() {
                return Err(self.error_at_current(
                    "expected a statement in match arm",
                    "this pattern has no statement body",
                ));
            }
            return Err(self.error_at_current(
                "multiple case labels per match arm are not implemented yet",
                "give each match pattern its own statement body",
            ));
        }

        let body_range = TokenRange::new(body_start, self.cursor);
        let body = StatementSequenceSyntax {
            span: range_span(self.lexed_code_block, body_range),
            statements,
        };
        Ok(MatchArmSyntax {
            span: span_between(head.span(), body.span()),
            head,
            body,
        })
    }

    /// Parses the pattern-and-colon head shared by both match forms.
    fn parse_match_arm_head(&mut self) -> Result<MatchArmHeadSyntax, ParseError> {
        if self.current_token_is_contextual_identifier("default") {
            let default_token = self.consume_current_token()?;
            let colon = self.expect_token_kind(TokenKind::Colon, "`:` after `default`")?;
            return Ok(MatchArmHeadSyntax {
                span: span_between(default_token.span(), colon.span()),
                case_token: None,
                pattern: MatchArmPatternSyntax::Default(default_token),
                colon,
            });
        }

        let case_token = self.expect_contextual_identifier("case", "`case` or `default`")?;
        let pattern = if self.current_token_kind() == Some(&TokenKind::Wildcard) {
            MatchArmPatternSyntax::Wildcard(self.consume_current_token()?)
        } else {
            let qualification = if self.current_token_kind() == Some(&TokenKind::Identifier)
                && self.next_token_kind() == Some(&TokenKind::Dot)
            {
                let name = self.consume_current_token()?;
                Some(IdentifierExpressionSyntax { name })
            } else {
                None
            };
            let dot = self.expect_token_kind(TokenKind::Dot, "`.` before an enum case pattern")?;
            let case_name = self.expect_user_defined_name("enum case pattern name")?;
            let payload = if self.current_token_kind() == Some(&TokenKind::LeftParenthesis)
                && !self.current_token_starts_line()
            {
                Some(self.parse_enum_case_payload_pattern()?)
            } else {
                None
            };
            MatchArmPatternSyntax::EnumCase(Box::new(EnumCasePatternSyntax {
                span: span_between(
                    qualification
                        .as_ref()
                        .map_or_else(|| dot.span(), IdentifierExpressionSyntax::span),
                    payload
                        .as_ref()
                        .map_or_else(|| case_name.span(), EnumCasePayloadPatternSyntax::span),
                ),
                qualification,
                dot,
                case_name,
                payload,
            }))
        };

        if self.current_token_is_contextual_identifier("where") {
            return Err(self.error_at_current(
                "match guards are not implemented yet",
                "this initial match subset accepts only an exact case or wildcard pattern",
            ));
        }
        let colon = self.expect_token_kind(TokenKind::Colon, "`:` after match pattern")?;
        Ok(MatchArmHeadSyntax {
            span: span_between(case_token.span(), colon.span()),
            case_token: Some(case_token),
            pattern,
            colon,
        })
    }

    /// Parses the deliberately narrow positional payload-pattern surface.
    ///
    /// Enum declaration labels are construction vocabulary, not destructuring
    /// properties. Accepting only `let <identifier>` and `_` here keeps that
    /// distinction grammatical and leaves richer recursive patterns for a
    /// later, explicit expansion of the match subset.
    fn parse_enum_case_payload_pattern(
        &mut self,
    ) -> Result<EnumCasePayloadPatternSyntax, ParseError> {
        let left_parenthesis =
            self.expect_token_kind(TokenKind::LeftParenthesis, "opening payload parenthesis")?;
        if self.current_token_kind() == Some(&TokenKind::RightParenthesis) {
            return Err(self.error_at_span(
                left_parenthesis.span(),
                "payload-free enum case patterns omit parentheses",
                "remove this empty payload clause",
            ));
        }

        let mut subpatterns = Vec::new();
        let mut comma_tokens = Vec::new();
        loop {
            let subpattern = if self.current_token_kind() == Some(&TokenKind::Wildcard) {
                EnumCasePayloadSubpatternSyntax::Wildcard(self.consume_current_token()?)
            } else if self.current_token_is_contextual_identifier("let") {
                let let_token = self.consume_current_token()?;
                if self.current_token_kind() == Some(&TokenKind::Wildcard) {
                    return Err(self.error_at_current(
                        "`let` payload sub-pattern must introduce a name",
                        "write `_` directly to ignore this payload position",
                    ));
                }
                let name = self.expect_user_defined_name("enum payload binding name")?;
                EnumCasePayloadSubpatternSyntax::Binding(EnumCasePayloadBindingPatternSyntax {
                    span: span_between(let_token.span(), name.span()),
                    let_token,
                    name,
                })
            } else if self.current_token_kind() == Some(&TokenKind::Identifier)
                && self.next_token_kind() == Some(&TokenKind::Colon)
            {
                return Err(self.error_at_current(
                    "enum case payload patterns are positional",
                    "remove this declaration-site label",
                ));
            } else {
                return Err(self.error_at_current(
                    "enum payload sub-pattern must be `let <name>` or `_`",
                    "introduce an arm-local name with `let`, or ignore this position with `_`",
                ));
            };
            subpatterns.push(subpattern);

            if self.current_token_kind() != Some(&TokenKind::Comma) {
                break;
            }
            comma_tokens.push(self.consume_current_token()?);
            if self.current_token_kind() == Some(&TokenKind::RightParenthesis) {
                return Err(self.error_at_current(
                    "trailing commas are not accepted in enum payload patterns",
                    "remove this trailing comma",
                ));
            }
        }

        let right_parenthesis =
            self.expect_token_kind(TokenKind::RightParenthesis, "closing payload parenthesis")?;
        Ok(EnumCasePayloadPatternSyntax {
            span: span_between(left_parenthesis.span(), right_parenthesis.span()),
            left_parenthesis,
            subpatterns,
            comma_tokens,
            right_parenthesis,
        })
    }

    /// Parses one source-exact condition-controlled loop.
    fn parse_while_statement(&mut self) -> Result<WhileStatementSyntax, ParseError> {
        self.context_stack.push("while parsing a `while` statement");

        let result = (|| {
            let while_token = self.expect_contextual_identifier("while", "`while`")?;
            let condition = self.parse_statement_condition(StatementConditionHead::While)?;
            let body = self.parse_required_statement_block(
                "expected a block after while condition",
                "expected `{` to begin the while body",
            )?;
            Ok(WhileStatementSyntax {
                span: span_between(while_token.span(), body.span()),
                while_token,
                condition,
                body,
            })
        })();

        self.context_stack.pop();
        result
    }

    /// Parses the ordinary expression controlling one statement construct.
    fn parse_statement_condition(
        &mut self,
        head: StatementConditionHead,
    ) -> Result<ExpressionSyntax, ParseError> {
        if self.current_tokens_begin_binding_condition() {
            return Err(self.error_at_current(
                "binding conditions are not implemented yet",
                head.ordinary_condition_label(),
            ));
        }
        if !self.current_token_can_start_primary_expression() {
            let (message, label) = head.missing_condition_diagnostic();
            return Err(self.error_at_current(message, label));
        }

        self.parse_expression()
    }

    /// Requires a braced block with construct-specific diagnostic wording.
    fn parse_required_statement_block(
        &mut self,
        message: &'static str,
        label: &'static str,
    ) -> Result<BlockSyntax, ParseError> {
        if self.current_token_kind() != Some(&TokenKind::LeftBrace) {
            return Err(self.error_at_current(message, label));
        }
        self.parse_block()
    }

    /// Parses one source-exact binding statement.
    ///
    /// Statement recognition has already selected a registered `let` or `var`
    /// introducer. Parsing then separates the receiver pattern, its optional
    /// whole-pattern ascription, and the initializer so later phases never need
    /// to reconstruct those boundaries from a flat token sequence.
    ///
    fn parse_binding_statement(&mut self) -> Result<BindingStatementSyntax, ParseError> {
        let introducer_token =
            self.expect_token_kind(TokenKind::Identifier, "binding introducer")?;
        let introducer = match introducer_token.text() {
            "let" => BindingIntroducerSyntax::Let(introducer_token),
            "var" => BindingIntroducerSyntax::Var(introducer_token),
            _ => unreachable!("only registered binding introducers reach binding parsing"),
        };
        let pattern = self.parse_binding_pattern()?;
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

    /// Parses one binding pattern and its optional whole-pattern ascription.
    ///
    /// The optional type expression uses the ordinary expression grammar. The
    /// following `=` is not an expression operator, so it provides an exact
    /// natural boundary at statement scope. Recursive tuple children instead
    /// stop at their comma or closing parenthesis.
    fn parse_binding_pattern(&mut self) -> Result<BindingPatternSyntax, ParseError> {
        self.parse_binding_pattern_with_boundary_check(true)
    }

    /// Parses one pattern while its enclosing grammar owns the next separator.
    fn parse_binding_pattern_with_boundary_check(
        &mut self,
        validate_successor: bool,
    ) -> Result<BindingPatternSyntax, ParseError> {
        let kind = match self.current_token_kind() {
            Some(TokenKind::Identifier) => {
                let name = self.consume_current_token()?;
                BindingPatternKindSyntax::Identifier(
                    self.validate_user_defined_name(name, "binding name")?,
                )
            }
            Some(TokenKind::Wildcard) => {
                BindingPatternKindSyntax::Wildcard(self.consume_current_token()?)
            }
            Some(TokenKind::LeftParenthesis) => {
                BindingPatternKindSyntax::Tuple(self.parse_tuple_binding_pattern()?)
            }
            _ => {
                return Err(self.error_at_current(
                    "expected a binding pattern",
                    "expected an identifier, `_`, or tuple pattern",
                ));
            }
        };

        if validate_successor
            && !matches!(
                self.current_token_kind(),
                Some(
                    TokenKind::Colon
                        | TokenKind::Equals
                        | TokenKind::Comma
                        | TokenKind::RightParenthesis
                )
            )
        {
            return Err(self.error_at_current(
                "expected binding-pattern punctuation",
                "expected `:`, `=`, `,`, or `)` after this binding pattern",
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
            .map_or_else(|| kind.span(), BindingPatternTypeAscriptionSyntax::span);
        let span = span_between(kind.span(), end_span);

        Ok(BindingPatternSyntax {
            span,
            kind,
            type_ascription,
        })
    }

    /// Parses a tuple's source-order binding children.
    ///
    /// Empty and singleton products have precise structural meanings, but this
    /// first binding surface accepts neither spelling. Rejecting them here
    /// keeps semantic checking focused on actual decomposition while retaining
    /// room to admit those cases later without changing valid programs.
    fn parse_tuple_binding_pattern(&mut self) -> Result<TupleBindingPatternSyntax, ParseError> {
        let left_parenthesis =
            self.expect_token_kind(TokenKind::LeftParenthesis, "tuple binding pattern")?;
        if self.current_token_kind() == Some(&TokenKind::RightParenthesis) {
            return Err(self.error_at_current(
                "empty tuple binding patterns are not implemented yet",
                "write `_` to discard a Unit value",
            ));
        }

        let mut elements = Vec::new();
        let mut comma_tokens = Vec::new();
        let right_parenthesis = loop {
            elements.push(self.parse_binding_pattern_with_boundary_check(false)?);
            match self.current_token_kind() {
                Some(TokenKind::Comma) => {
                    comma_tokens.push(self.consume_current_token()?);
                    if self.current_token_kind() == Some(&TokenKind::RightParenthesis) {
                        if elements.len() == 1 {
                            return Err(self.error_at_current(
                                "singleton tuple binding patterns are not implemented yet",
                                "the first tuple binding surface requires at least two elements",
                            ));
                        }
                        break self.consume_current_token()?;
                    }
                }
                Some(TokenKind::RightParenthesis) if elements.len() >= 2 => {
                    break self.consume_current_token()?;
                }
                Some(TokenKind::RightParenthesis) => {
                    return Err(self.error_at_current(
                        "singleton tuple binding patterns are not implemented yet",
                        "the first tuple binding surface requires at least two elements",
                    ));
                }
                _ => {
                    return Err(self.error_at_current(
                        "expected `,` or `)` after tuple binding element",
                        "this token cannot separate tuple binding elements",
                    ));
                }
            }
        };
        let span = span_between(left_parenthesis.span(), right_parenthesis.span());

        Ok(TupleBindingPatternSyntax {
            span,
            left_parenthesis,
            elements,
            comma_tokens,
            right_parenthesis,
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

        let type_expression = self.parse_postfix_expression(boundary)?;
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
        let first_operand = self.parse_postfix_expression(boundary)?;
        if !self.current_token_continues_infix_sequence(boundary)? {
            return Ok(first_operand);
        }

        let first_span = first_operand.span();
        let mut operands = vec![first_operand];
        let mut operators = Vec::new();
        let last_span = loop {
            operators.push(self.consume_current_token()?);
            let operand = self.parse_postfix_expression(boundary)?;
            let operand_span = operand.span();
            operands.push(operand);

            if !self.current_token_continues_infix_sequence(boundary)? {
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

    /// Reports whether the current token is an admitted infix occurrence.
    ///
    /// Prefix and postfix occurrences are diagnosed here before a flat infix
    /// node can erase their lexical intent. A closing angle that still belongs
    /// to a generic boundary is handled before classification; any symbolic
    /// suffix left after the final closer is classified as its own fragment.
    fn current_token_continues_infix_sequence(
        &mut self,
        boundary: ExpressionBoundary,
    ) -> Result<bool, ParseError> {
        if boundary == ExpressionBoundary::ClosingAngle
            && self.current_token_starts_with_closing_angle()
        {
            if self.expression_parse_purpose == ExpressionParsePurpose::GenericApplicationProbe
                && self.current_operator_fixity() == Some(OperatorFixity::Infix)
                && !self.take_generic_probe_decision(GenericProbeDecisionKind::ClosingAngle)
            {
                return Ok(true);
            }
            return Ok(false);
        }

        if self.current_token_kind() != Some(&TokenKind::Operator) {
            return Ok(false);
        }

        match self.current_operator_fixity() {
            Some(OperatorFixity::Infix) => Ok(true),
            Some(fixity @ (OperatorFixity::Prefix | OperatorFixity::Postfix)) => {
                Err(self.unsupported_operator_expression_error(fixity))
            }
            None => Ok(false),
        }
    }

    fn parse_postfix_expression(
        &mut self,
        boundary: ExpressionBoundary,
    ) -> Result<ExpressionSyntax, ParseError> {
        let mut expression = self.parse_primary_expression(boundary)?;

        loop {
            if self.current_token_kind() == Some(&TokenKind::LeftParenthesis) {
                expression =
                    ExpressionSyntax::Call(Box::new(self.parse_call_expression(expression)?));
                continue;
            }

            if self.current_token_kind() == Some(&TokenKind::LeftBracket) {
                expression = ExpressionSyntax::SubscriptAccess(Box::new(
                    self.parse_subscript_access_expression(expression)?,
                ));
                continue;
            }

            if self.current_token_starts_with_opening_angle() {
                if self.expression_parse_purpose == ExpressionParsePurpose::GenericApplicationProbe
                    && self.take_generic_probe_decision(GenericProbeDecisionKind::NestedApplication)
                {
                    let generic_application =
                        self.parse_generic_application_expression(expression)?;
                    expression =
                        ExpressionSyntax::GenericApplication(Box::new(generic_application));
                    continue;
                }
                if self.expression_parse_purpose == ExpressionParsePurpose::Committed {
                    if let Some(generic_application) =
                        self.try_parse_generic_application_candidate(&expression, boundary)?
                    {
                        expression =
                            ExpressionSyntax::GenericApplication(Box::new(generic_application));
                        continue;
                    }
                }
            }

            if self.current_token_kind() == Some(&TokenKind::Dot) {
                expression = ExpressionSyntax::MemberAccess(Box::new(
                    self.parse_member_access_expression(expression)?,
                ));
                continue;
            }

            if self.expression_parse_purpose == ExpressionParsePurpose::GenericApplicationProbe
                && self.current_operator_fixity() == Some(OperatorFixity::Postfix)
            {
                if boundary == ExpressionBoundary::ClosingAngle
                    && self.current_token_starts_with_closing_angle()
                    && self.take_generic_probe_decision(GenericProbeDecisionKind::ClosingAngle)
                {
                    break;
                }
                // The committed parser diagnoses this reserved form. During a
                // generic-suffix probe only its structural position matters;
                // consuming it lets a later `>` prove the surrounding suffix.
                self.record_reserved_operator_probe_error(OperatorFixity::Postfix);
                self.consume_current_token()?;
                continue;
            }

            break;
        }

        Ok(expression)
    }

    /// Parses a generic candidate by backtracking all nested angle choices.
    ///
    /// Generic application and infix angles deliberately overlap. Each probe
    /// attempt prefers nested generic applications and closing delimiters, then
    /// revisits the most recent choice when that greedy interpretation prevents
    /// the outer candidate from reaching a valid continuation. The successful
    /// attempt's CST and cursor are published directly, so its chosen token
    /// fragments never need to be reconstructed by a second parse.
    ///
    /// Probe-only prefix/postfix placeholders establish structural viability
    /// for forms such as `Foo<+value>`, but their focused unsupported-fixity
    /// error is retained and returned instead of publishing placeholder CST.
    /// If every well-formed alternative fails, conservative malformed-shell
    /// recovery may retain the farthest argument diagnostic. Every other path
    /// restores the exact cursor and pending token fragment.
    fn try_parse_generic_application_candidate(
        &mut self,
        base: &ExpressionSyntax,
        boundary: ExpressionBoundary,
    ) -> Result<Option<GenericApplicationExpressionSyntax>, ParseError> {
        debug_assert_eq!(
            self.expression_parse_purpose,
            ExpressionParsePurpose::Committed
        );
        debug_assert!(self.generic_application_probe.is_none());
        if !self.generic_candidate_has_possible_closer() {
            return Ok(None);
        }

        let saved_cursor = self.cursor;
        let saved_fragment = self.pending_token_fragment.clone();
        let saved_context_depth = self.context_stack.len();
        // Limiting replay to the square of the remaining token count replaces
        // exponential choice enumeration with a deterministic polynomial
        // resource bound. Contextual angle splitting currently copies operator
        // suffix text, so the conservative source-size bound is O(n⁴), not the
        // tighter O(n³) bound a span-only fragment representation could provide.
        // Ordinary generic syntax uses only a small fraction of this budget;
        // unusually ambiguous valid source can make its roles explicit with
        // parentheses.
        let remaining_tokens = self.range.end().saturating_sub(saved_cursor).max(1);
        let attempt_budget = remaining_tokens.saturating_mul(remaining_tokens);
        let mut attempts = 0usize;
        let mut farthest_error: Option<ParseError> = None;
        self.expression_parse_purpose = ExpressionParsePurpose::GenericApplicationProbe;
        self.generic_application_probe = Some(GenericApplicationProbeState::default());

        loop {
            if attempts == attempt_budget {
                self.cursor = saved_cursor;
                self.pending_token_fragment = saved_fragment;
                self.expression_parse_purpose = ExpressionParsePurpose::Committed;
                self.generic_application_probe = None;
                return Err(self.error_at_current(
                    "angle syntax requires excessive ambiguity exploration",
                    "parenthesize operator expressions to make the angle roles explicit",
                ));
            }
            attempts += 1;
            self.cursor = saved_cursor;
            self.pending_token_fragment = saved_fragment.clone();
            let probe = self
                .generic_application_probe
                .as_mut()
                .expect("a generic probe should own its decision state");
            probe.next_decision = 0;
            probe.reserved_operator_error = None;

            let parsed = self.parse_generic_application_expression(base.clone());
            let used_decisions = self
                .generic_application_probe
                .as_ref()
                .expect("a generic probe should retain its decision state")
                .next_decision;
            self.generic_application_probe
                .as_mut()
                .expect("a generic probe should retain its decision state")
                .decisions
                .truncate(used_decisions);

            if let Ok(application) = parsed {
                if self.current_token_can_follow_committed_generic_application(boundary) {
                    let reserved_error = self
                        .generic_application_probe
                        .as_mut()
                        .and_then(|probe| probe.reserved_operator_error.take());
                    self.expression_parse_purpose = ExpressionParsePurpose::Committed;
                    self.generic_application_probe = None;
                    debug_assert_eq!(
                        self.context_stack.len(),
                        saved_context_depth,
                        "expression probing must not change diagnostic context"
                    );
                    if let Some(error) = reserved_error {
                        self.cursor = saved_cursor;
                        self.pending_token_fragment = saved_fragment;
                        return Err(error);
                    }
                    return Ok(Some(application));
                }
            } else if let Err(error) = parsed {
                let error_offset = error.diagnostic().primary().span().start().offset();
                let should_replace = farthest_error.as_ref().is_none_or(|current| {
                    current.diagnostic().primary().span().start().offset() <= error_offset
                });
                if should_replace {
                    farthest_error = Some(error);
                }
            }

            if !self.backtrack_generic_probe_decisions() {
                break;
            }
        }

        self.cursor = saved_cursor;
        self.pending_token_fragment = saved_fragment.clone();
        self.expression_parse_purpose = ExpressionParsePurpose::Committed;
        self.generic_application_probe = None;
        let malformed_candidate_is_committable = farthest_error.is_some()
            && self.malformed_generic_candidate_has_conservative_closing_edge(boundary);
        self.cursor = saved_cursor;
        self.pending_token_fragment = saved_fragment;
        debug_assert_eq!(
            self.context_stack.len(),
            saved_context_depth,
            "expression probing must not change diagnostic context"
        );

        if malformed_candidate_is_committable {
            return Err(farthest_error.expect("malformed commitment requires a parse error"));
        }
        Ok(None)
    }

    /// Rejects an unclosed candidate before entering ambiguity backtracking.
    ///
    /// A contextual generic closer must originate in an operator token that
    /// contains `>` before the tentative suffix reaches a structural boundary.
    /// The scan balances ordinary grouping and recognizes unambiguous implicit
    /// statement edges, so a `>` in a containing expression or later statement
    /// cannot make an unclosed candidate enter expensive ambiguity replay. It
    /// deliberately remains permissive within that shell: spellings such as
    /// `<+>` may pass the preflight and be rejected by the exact parser. Long
    /// chains containing only `<` therefore remain linear ordinary infix
    /// syntax.
    fn generic_candidate_has_possible_closer(&self) -> bool {
        if self
            .current_token_text()
            .is_some_and(|text| text.contains('>'))
        {
            return true;
        }

        let first_later_token = if self.pending_token_fragment.is_some() {
            self.cursor
        } else {
            self.cursor.saturating_add(1)
        };
        let mut grouping = Vec::new();
        // The tentative `<` requires an argument, so a primary on the next line
        // initially continues the same expression. Scanned tokens update this
        // bit only when they can finish the parser's implemented postfix
        // surface; it lets `value\nnext` end a statement without misclassifying
        // `Foo<\nT>` or `Foo<T,\nU>`.
        let mut previous_can_end_postfix_expression = false;
        for token_index in first_later_token..self.range.end() {
            let token = &self.lexed_code_block.tokens()[token_index];
            let info = self.lexed_code_block.lexeme_info(token.raw_token());
            let kind = match info.kind() {
                LexemeKind::Token(kind) => kind,
                LexemeKind::Trivia(_) => unreachable!("attached parser tokens are not trivia"),
            };

            // At a line boundary after a complete postfix expression, this is
            // the full continuation surface implemented by the expression and
            // generic-list parsers. Every other token either starts a new
            // statement/body or is invalid at this point, and therefore cannot
            // lend a later `>` to the tentative suffix.
            let continues_tentative_argument = matches!(
                kind,
                TokenKind::LeftParenthesis
                    | TokenKind::Dot
                    | TokenKind::Operator
                    | TokenKind::Comma
            ) || (kind == &TokenKind::Identifier
                && info.text() == "as");
            let starts_line = token
                .leading_trivia()
                .iter()
                .any(|trivia| trivia_starts_line(self.lexed_code_block, *trivia));
            if grouping.is_empty()
                && previous_can_end_postfix_expression
                && starts_line
                && !continues_tentative_argument
            {
                return false;
            }

            match kind {
                TokenKind::LeftParenthesis => grouping.push(GroupingDelimiter::Parenthesis),
                TokenKind::LeftBracket => grouping.push(GroupingDelimiter::Bracket),
                TokenKind::LeftBrace => grouping.push(GroupingDelimiter::Brace),
                TokenKind::RightParenthesis
                    if grouping.pop() != Some(GroupingDelimiter::Parenthesis) =>
                {
                    return false;
                }
                TokenKind::RightBracket if grouping.pop() != Some(GroupingDelimiter::Bracket) => {
                    return false;
                }
                TokenKind::RightBrace if grouping.pop() != Some(GroupingDelimiter::Brace) => {
                    return false;
                }
                TokenKind::Semicolon if grouping.is_empty() => return false,
                TokenKind::Operator if grouping.is_empty() && info.text().contains('>') => {
                    return true;
                }
                _ => {}
            }

            previous_can_end_postfix_expression = matches!(
                kind,
                TokenKind::Identifier
                    | TokenKind::IntegerLiteral
                    | TokenKind::StringLiteral
                    | TokenKind::RightParenthesis
                    | TokenKind::RightBracket
            ) && !(kind == &TokenKind::Identifier
                && info.text() == "as");
        }
        false
    }

    /// Returns the prescribed choice at the next point in the active attempt.
    fn take_generic_probe_decision(&mut self, kind: GenericProbeDecisionKind) -> bool {
        let probe = self
            .generic_application_probe
            .as_mut()
            .expect("probe decisions are available only during generic probing");
        let index = probe.next_decision;
        if probe
            .decisions
            .get(index)
            .is_some_and(|decision| decision.kind != kind)
        {
            probe.decisions.truncate(index);
        }
        if index == probe.decisions.len() {
            probe.decisions.push(GenericProbeDecision {
                kind,
                choose_delimited_form: true,
            });
        }
        let choice = probe.decisions[index].choose_delimited_form;
        probe.next_decision += 1;
        choice
    }

    /// Revisits the latest still-greedy decision for the next probe attempt.
    fn backtrack_generic_probe_decisions(&mut self) -> bool {
        let probe = self
            .generic_application_probe
            .as_mut()
            .expect("backtracking requires an active generic probe");
        probe.decisions.truncate(probe.next_decision);
        let Some(index) = probe
            .decisions
            .iter()
            .rposition(|decision| decision.choose_delimited_form)
        else {
            return false;
        };
        probe.decisions[index].choose_delimited_form = false;
        probe.decisions.truncate(index + 1);
        true
    }

    /// Retains a selected-subset error while a probe consumes its placeholder.
    fn record_reserved_operator_probe_error(&mut self, fixity: OperatorFixity) {
        let error = self.unsupported_operator_expression_error(fixity);
        let probe = self
            .generic_application_probe
            .as_mut()
            .expect("reserved placeholders exist only during generic probing");
        probe.reserved_operator_error.get_or_insert(error);
    }

    /// Conservatively looks for a closing edge after malformed arguments.
    ///
    /// The ordinary generic parser deliberately stops at the first malformed
    /// argument token. A plausible later `>` can still select generic
    /// application so the committed parse reports that original argument error.
    /// Otherwise `Array<, Int32>` would be reinterpreted as an infix sequence
    /// and diagnosed at `<` instead of at the comma.
    ///
    /// This is intentionally a conservative diagnostic-recovery recognizer,
    /// not a second generic parser. It replays from the tentative opener and
    /// balances parentheses, brackets, braces, and nested leading angle
    /// fragments. An unmatched group closer or top-level semicolon ends the
    /// candidate rather than lending it a `>` from an outer construct. Only
    /// leading angle fragments participate, so `<+>` remains one infix
    /// occurrence: the surviving `+>` fragment is not invented into a closer.
    fn malformed_generic_candidate_has_conservative_closing_edge(
        &mut self,
        boundary: ExpressionBoundary,
    ) -> bool {
        if self
            .consume_opening_angle("opening generic argument angle")
            .is_err()
        {
            return false;
        }

        let mut nested_angle_depth = 0usize;
        let mut grouping = Vec::new();

        while !self.is_at_end() {
            match self.current_token_kind() {
                Some(TokenKind::LeftParenthesis) => {
                    grouping.push(GroupingDelimiter::Parenthesis);
                    if self.consume_current_token().is_err() {
                        return false;
                    }
                    continue;
                }
                Some(TokenKind::LeftBracket) => {
                    grouping.push(GroupingDelimiter::Bracket);
                    if self.consume_current_token().is_err() {
                        return false;
                    }
                    continue;
                }
                Some(TokenKind::LeftBrace) => {
                    grouping.push(GroupingDelimiter::Brace);
                    if self.consume_current_token().is_err() {
                        return false;
                    }
                    continue;
                }
                Some(TokenKind::RightParenthesis) => {
                    if grouping.pop() != Some(GroupingDelimiter::Parenthesis) {
                        return false;
                    }
                    if self.consume_current_token().is_err() {
                        return false;
                    }
                    continue;
                }
                Some(TokenKind::RightBracket) => {
                    if grouping.pop() != Some(GroupingDelimiter::Bracket) {
                        return false;
                    }
                    if self.consume_current_token().is_err() {
                        return false;
                    }
                    continue;
                }
                Some(TokenKind::RightBrace) => {
                    if grouping.pop() != Some(GroupingDelimiter::Brace) {
                        return false;
                    }
                    if self.consume_current_token().is_err() {
                        return false;
                    }
                    continue;
                }
                Some(TokenKind::Semicolon) if grouping.is_empty() => return false,
                _ => {}
            }

            if self.current_token_starts_with_opening_angle() {
                if self
                    .consume_opening_angle("nested opening generic argument angle")
                    .is_err()
                {
                    return false;
                }
                nested_angle_depth += 1;
                continue;
            }

            if self.current_token_starts_with_closing_angle() {
                if !grouping.is_empty() && nested_angle_depth == 0 {
                    // Inside an ordinary grouping construct, a leading `>` may
                    // be an operator. Keep it whole rather than treating it as
                    // the tentative outer shell's closer.
                    if self.consume_current_token().is_err() {
                        return false;
                    }
                    continue;
                }
                if self
                    .consume_closing_angle("closing generic argument angle")
                    .is_err()
                {
                    return false;
                }
                if nested_angle_depth == 0 && grouping.is_empty() {
                    return self.current_token_can_follow_committed_generic_application(boundary);
                }
                nested_angle_depth = nested_angle_depth.saturating_sub(1);
                continue;
            }

            if self.consume_current_token().is_err() {
                return false;
            }
        }

        false
    }

    /// Reports whether a parsed generic application may commit at this edge.
    ///
    /// An adjacent ordinary operand or a prefix operator rejects the generic
    /// interpretation, which makes `left < middle > right` one flat infix
    /// sequence. A leading `>` is a valid handoff to an immediately enclosing
    /// generic list; the active outer probe then decides whether that occurrence
    /// closes the list or remains an infix/postfix operator.
    ///
    /// Parentheses and member access are postfix continuations. Infix/postfix
    /// operators are structurally valid continuations, while the selected
    /// subset may diagnose postfix execution later. The listed separators and
    /// delimiters are the expression/declaration boundaries implemented by the
    /// surrounding grammar. Contextual `as`, `for`, and `where` are its only
    /// identifier-shaped continuations or boundaries.
    fn current_token_can_follow_committed_generic_application(
        &self,
        boundary: ExpressionBoundary,
    ) -> bool {
        if self.is_at_end() {
            return boundary == ExpressionBoundary::Ordinary;
        }
        if boundary == ExpressionBoundary::ClosingAngle
            && self.current_token_starts_with_closing_angle()
        {
            return true;
        }
        if self.current_token_starts_line() {
            return true;
        }

        match self.current_token_kind() {
            Some(TokenKind::Identifier) => {
                matches!(self.current_token_text(), Some("as" | "for" | "where"))
            }
            Some(
                TokenKind::IntegerLiteral
                | TokenKind::StringLiteral
                | TokenKind::LeftBracket
                | TokenKind::Wildcard
                | TokenKind::ScrapReference
                | TokenKind::ScrapDefinition { .. }
                | TokenKind::Invalid,
            ) => false,
            Some(TokenKind::Operator) => matches!(
                self.current_operator_fixity(),
                Some(OperatorFixity::Infix | OperatorFixity::Postfix)
            ),
            Some(
                TokenKind::LeftParenthesis
                | TokenKind::RightParenthesis
                | TokenKind::LeftBrace
                | TokenKind::RightBrace
                | TokenKind::RightBracket
                | TokenKind::Comma
                | TokenKind::Colon
                | TokenKind::Semicolon
                | TokenKind::Dot
                | TokenKind::Equals,
            ) => true,
            Some(TokenKind::Arrow | TokenKind::AtSign) => false,
            None => false,
        }
    }

    fn parse_primary_expression(
        &mut self,
        boundary: ExpressionBoundary,
    ) -> Result<ExpressionSyntax, ParseError> {
        if self.current_tokens_begin_match_expression() {
            return self
                .parse_match_expression()
                .map(Box::new)
                .map(ExpressionSyntax::Match);
        }
        if self.current_tokens_begin_unsafe_call() {
            return self
                .parse_unsafe_call_expression(boundary)
                .map(Box::new)
                .map(ExpressionSyntax::UnsafeCall);
        }
        if self.current_tokens_begin_array_type() {
            return self
                .parse_array_type_expression(boundary)
                .map(Box::new)
                .map(ExpressionSyntax::ArrayType);
        }
        if self.current_tokens_begin_function_type() {
            return self
                .parse_function_type_expression(boundary)
                .map(Box::new)
                .map(ExpressionSyntax::FunctionType);
        }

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
            Some(TokenKind::LeftBracket) => self.parse_array_literal_expression(),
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
                    let operand = self.parse_postfix_expression(boundary)?;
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
            Some(TokenKind::Operator) => match self.current_operator_fixity() {
                Some(OperatorFixity::Prefix) if self.current_token_text() == Some("-") => {
                    let operator = self.consume_current_token()?;
                    if self.current_token_kind() != Some(&TokenKind::IntegerLiteral) {
                        return Err(self.error_at_span(
                            operator.span(),
                            "prefix operator expressions are not implemented yet",
                            "this operator has prefix fixity",
                        ));
                    }
                    let token = self.consume_current_token()?;
                    let operand =
                        ExpressionSyntax::IntegerLiteral(LiteralExpressionSyntax { token });
                    Ok(ExpressionSyntax::PrefixOperator(Box::new(
                        PrefixOperatorExpressionSyntax {
                            span: span_between(operator.span(), operand.span()),
                            operator,
                            operand,
                        },
                    )))
                }
                Some(OperatorFixity::Prefix)
                    if self.expression_parse_purpose
                        == ExpressionParsePurpose::GenericApplicationProbe =>
                {
                    self.record_reserved_operator_probe_error(OperatorFixity::Prefix);
                    self.consume_current_token()?;
                    self.parse_postfix_expression(boundary)
                }
                Some(fixity @ (OperatorFixity::Prefix | OperatorFixity::Postfix)) => {
                    Err(self.unsupported_operator_expression_error(fixity))
                }
                Some(OperatorFixity::Infix) | None => Err(self.error_at_current(
                    "expected an expression",
                    "an infix operator requires a left operand",
                )),
            },
            _ => Err(self.error_at_current(
                "expected an expression",
                "this token cannot start an expression",
            )),
        }
    }

    /// Parses a value-producing match with one expression per arm.
    fn parse_match_expression(&mut self) -> Result<MatchExpressionSyntax, ParseError> {
        self.context_stack.push("while parsing a match expression");

        let result = (|| {
            let match_token = self.expect_contextual_identifier("match", "`match`")?;
            if !self.current_token_can_start_primary_expression() {
                return Err(self.error_at_current(
                    "expected a scrutinee after `match`",
                    "this match expression has no scrutinee",
                ));
            }
            let scrutinee = self.parse_expression()?;
            let left_brace =
                self.expect_token_kind(TokenKind::LeftBrace, "`{` after match scrutinee")?;
            let mut arms = Vec::new();

            while !self.is_at_end() && self.current_token_kind() != Some(&TokenKind::RightBrace) {
                if self.current_token_kind() == Some(&TokenKind::ScrapReference) {
                    return Err(self.error_at_current(
                        "match-arm scraps are not implemented yet",
                        "write match arms directly in this initial subset",
                    ));
                }
                let head = self.parse_match_arm_head()?;
                if self.current_tokens_begin_match_arm_head() {
                    return Err(self.error_at_current(
                        "multiple case labels per match arm are not implemented yet",
                        "give each match pattern its own result expression",
                    ));
                }
                if self.current_token_kind() == Some(&TokenKind::RightBrace) {
                    return Err(self.error_at_current(
                        "expected a result expression after match arm label",
                        "each expression match arm produces one value",
                    ));
                }
                let expression = self.parse_expression()?;
                arms.push(MatchExpressionArmSyntax {
                    span: span_between(head.span(), expression.span()),
                    head,
                    expression,
                });
            }

            let right_brace =
                self.expect_token_kind(TokenKind::RightBrace, "`}` after match arms")?;
            Ok(MatchExpressionSyntax {
                span: span_between(match_token.span(), right_brace.span()),
                match_token,
                scrutinee: Box::new(scrutinee),
                left_brace,
                arms,
                right_brace,
            })
        })();

        self.context_stack.pop();
        result
    }

    /// Parses one or more fixed or reserved Array dimensions and an element.
    ///
    /// The opening `Array [` pair commits to this grammar independent of
    /// trivia. Counts use the ordinary expression grammar; `]` already forms a
    /// hard token boundary, so no array-specific precedence rule is needed.
    /// The element uses one complete postfix expression, matching the operand
    /// ownership of `some` and `any` without absorbing a surrounding ascription
    /// or symbolic infix sequence.
    fn parse_array_type_expression(
        &mut self,
        boundary: ExpressionBoundary,
    ) -> Result<ArrayTypeExpressionSyntax, ParseError> {
        debug_assert!(self.current_tokens_begin_array_type());
        let array_token = self.expect_contextual_identifier("Array", "array type introducer")?;
        let mut dimensions = Vec::new();

        while self.current_token_kind() == Some(&TokenKind::LeftBracket) {
            let left_bracket =
                self.expect_token_kind(TokenKind::LeftBracket, "opening array dimension")?;
            let count = if self.current_token_kind() == Some(&TokenKind::RightBracket) {
                None
            } else {
                Some(self.parse_expression()?)
            };
            if self.current_token_kind() != Some(&TokenKind::RightBracket) {
                return Err(self.error_at_current(
                    "expected `]` to close an array dimension",
                    "one array dimension contains exactly one count expression",
                ));
            }
            let right_bracket = self.consume_current_token()?;
            dimensions.push(ArrayTypeDimensionSyntax {
                span: span_between(left_bracket.span(), right_bracket.span()),
                left_bracket,
                count,
                right_bracket,
            });
        }

        let final_dimension = dimensions
            .last()
            .expect("the Array semi-keyword requires one opening bracket");
        if !self.current_token_can_start_primary_expression() {
            return Err(self.error_at_span(
                final_dimension.right_bracket().span(),
                "array bracket syntax requires an element type",
                "write `Array [count] Element`; `Array[Element]` is not Lace array type syntax",
            ));
        }

        let element_type = self.parse_postfix_expression(boundary)?;
        Ok(ArrayTypeExpressionSyntax {
            span: span_between(array_token.span(), element_type.span()),
            array_token,
            dimensions,
            element_type,
        })
    }

    /// Parses the two meanings of a parenthesis-delimited prefix.
    ///
    /// Empty parentheses are the zero-element tuple that denotes Unit. A
    /// nonempty pair first parses one complete expression, including an
    /// independently collected infix sequence. The following token then
    /// disambiguates the form: `)` completes grouping, while `,` commits to a
    /// tuple whose remaining elements and optional trailing comma are parsed
    /// separately.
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
            return self.parse_nonempty_tuple_expression(left_parenthesis, expression);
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

    /// Parses the element sequence after the first comma commits to tuple syntax.
    ///
    /// Tuple syntax needs at least two elements, so a closing parenthesis
    /// immediately after the first comma receives the one-element diagnostic.
    /// Once a second element exists, every later comma is retained and a final
    /// comma may directly precede the closing parenthesis.
    ///
    fn parse_nonempty_tuple_expression(
        &mut self,
        left_parenthesis: SyntaxToken,
        first_element: ExpressionSyntax,
    ) -> Result<ExpressionSyntax, ParseError> {
        let first_comma = self.expect_token_kind(TokenKind::Comma, "tuple comma")?;
        if self.current_token_kind() == Some(&TokenKind::RightParenthesis) {
            return Err(self.error_at_span(
                first_comma.span(),
                "a one-element tuple requires `Tuple(value)`",
                "this trailing comma cannot form a one-element tuple",
            ));
        }

        let mut elements = vec![first_element];
        let mut comma_tokens = vec![first_comma];
        loop {
            elements.push(self.parse_expression()?);
            if self.current_token_kind() != Some(&TokenKind::Comma) {
                break;
            }

            comma_tokens.push(self.consume_current_token()?);
            if self.current_token_kind() == Some(&TokenKind::RightParenthesis) {
                break;
            }
        }

        if self.current_token_kind() != Some(&TokenKind::RightParenthesis) {
            return Err(self.error_at_current(
                "expected `)` to close tuple expression",
                "this tuple expression has no closing delimiter",
            ));
        }
        let right_parenthesis = self.consume_current_token()?;
        let span = span_between(left_parenthesis.span(), right_parenthesis.span());

        Ok(ExpressionSyntax::Tuple(Box::new(TupleExpressionSyntax {
            span,
            left_parenthesis,
            elements,
            comma_tokens,
            right_parenthesis,
        })))
    }

    /// Parses one source-faithful array initializer sequence.
    ///
    /// Each element uses the complete ordinary expression grammar. Commas and
    /// the closing bracket are already structural expression boundaries, so
    /// nested calls, tuples, arrays, and symbolic infix sequences remain owned
    /// by their element. A colon in either the empty-dictionary position or
    /// after one element diagnoses dictionary syntax explicitly rather than
    /// misreporting an expression or missing array delimiter.
    fn parse_array_literal_expression(&mut self) -> Result<ExpressionSyntax, ParseError> {
        let left_bracket =
            self.expect_token_kind(TokenKind::LeftBracket, "opening array bracket")?;
        let mut elements = Vec::new();
        let mut comma_tokens = Vec::new();

        while self.current_token_kind() != Some(&TokenKind::RightBracket) {
            if self.current_token_kind() == Some(&TokenKind::Colon) {
                return Err(self.error_at_current(
                    "dictionary literals are not implemented yet",
                    "this colon cannot separate an array element from another expression",
                ));
            }
            if self.is_at_end() {
                return Err(self.error_at_current(
                    "expected `]` to close array literal",
                    "this array initializer sequence has no closing delimiter",
                ));
            }
            let element = self.parse_expression()?;
            if elements.is_empty() && self.current_token_kind() == Some(&TokenKind::Semicolon) {
                let semicolon_token = self.consume_current_token()?;
                if self.current_token_kind() == Some(&TokenKind::RightBracket) || self.is_at_end() {
                    return Err(self.error_at_current(
                        "expected a compile-time count after `;`",
                        "this repeated Array has no count expression",
                    ));
                }
                let count = self.parse_expression()?;
                if self.current_token_kind() != Some(&TokenKind::RightBracket) {
                    return Err(self.error_at_current(
                        "expected `]` after repeated Array count",
                        "a repeated Array contains exactly one element and one count",
                    ));
                }
                let right_bracket = self.consume_current_token()?;
                let span = span_between(left_bracket.span(), right_bracket.span());
                return Ok(ExpressionSyntax::RepeatedArray(Box::new(
                    RepeatedArrayExpressionSyntax {
                        span,
                        left_bracket,
                        element,
                        semicolon_token,
                        count,
                        right_bracket,
                    },
                )));
            }
            elements.push(element);
            if self.current_token_kind() == Some(&TokenKind::Colon) {
                return Err(self.error_at_current(
                    "dictionary literals are not implemented yet",
                    "this colon cannot separate an array element from another expression",
                ));
            }
            if self.current_token_kind() != Some(&TokenKind::Comma) {
                break;
            }
            comma_tokens.push(self.consume_current_token()?);
            if self.current_token_kind() == Some(&TokenKind::RightBracket) {
                break;
            }
        }

        if self.current_token_kind() != Some(&TokenKind::RightBracket) {
            return Err(self.error_at_current(
                "expected `]` to close array literal",
                "this array initializer sequence has no closing delimiter",
            ));
        }
        let right_bracket = self.consume_current_token()?;
        let span = span_between(left_bracket.span(), right_bracket.span());

        Ok(ExpressionSyntax::ArrayLiteral(Box::new(
            ArrayLiteralExpressionSyntax {
                span,
                left_bracket,
                elements,
                comma_tokens,
                right_bracket,
            },
        )))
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
                arguments.push(self.parse_call_argument()?);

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

    /// Parses one postfix bracket list without imposing an operation's arity.
    ///
    /// Brackets and commas are syntactic boundaries, so each argument uses the
    /// common call-site grammar and retains its optional external label around
    /// one complete ordinary expression. A comma followed by `]` records a
    /// trailing comma; no synthetic argument is introduced.
    fn parse_subscript_access_expression(
        &mut self,
        base: ExpressionSyntax,
    ) -> Result<SubscriptAccessExpressionSyntax, ParseError> {
        let left_bracket =
            self.expect_token_kind(TokenKind::LeftBracket, "opening subscript bracket")?;
        let mut arguments = Vec::new();
        let mut comma_tokens = Vec::new();

        while self.current_token_kind() != Some(&TokenKind::RightBracket) {
            if self.is_at_end() {
                return Err(self.error_at_current(
                    "expected `]` to close subscript access",
                    "this subscript argument list has no closing delimiter",
                ));
            }

            arguments.push(self.parse_call_argument()?);
            if self.current_token_kind() != Some(&TokenKind::Comma) {
                break;
            }

            comma_tokens.push(self.consume_current_token()?);
            if self.current_token_kind() == Some(&TokenKind::RightBracket) {
                break;
            }
        }

        if self.current_token_kind() != Some(&TokenKind::RightBracket) {
            return Err(self.error_at_current(
                "expected `]` to close subscript access",
                "this subscript argument list has no closing delimiter",
            ));
        }
        let right_bracket = self.consume_current_token()?;
        let span = span_between(base.span(), right_bracket.span());

        Ok(SubscriptAccessExpressionSyntax {
            span,
            base,
            left_bracket,
            arguments,
            comma_tokens,
            right_bracket,
        })
    }

    /// Parses a contextual marker and the one postfix call it authorizes.
    ///
    /// The operand parser may construct a named, qualified, generic, or future
    /// indirect call, but the completed operand must itself be a call. This
    /// keeps `unsafe f()` local to `f()` without giving arbitrary expressions
    /// or enclosing argument lists a broad unsafe region.
    fn parse_unsafe_call_expression(
        &mut self,
        boundary: ExpressionBoundary,
    ) -> Result<UnsafeCallExpressionSyntax, ParseError> {
        debug_assert!(self.current_tokens_begin_unsafe_call());
        let unsafe_token = self.expect_contextual_identifier("unsafe", "`unsafe`")?;
        let expression = self.parse_postfix_expression(boundary)?;
        let ExpressionSyntax::Call(call) = expression else {
            return Err(self.error_at_span(
                expression.span(),
                "expected a call after `unsafe`",
                "this expression is not a call",
            ));
        };
        let span = span_between(unsafe_token.span(), call.span());

        Ok(UnsafeCallExpressionSyntax {
            span,
            unsafe_token,
            call,
        })
    }

    /// Parses one source argument after call grammar has selected label position.
    ///
    fn parse_call_argument(&mut self) -> Result<CallArgumentSyntax, ParseError> {
        if self.current_token_kind() == Some(&TokenKind::Wildcard)
            && self.next_token_kind() == Some(&TokenKind::Colon)
        {
            return Err(self.error_at_current(
                "`_` cannot be used as an external argument label",
                "an unlabeled argument is written without a label and colon",
            ));
        }

        let label_clause = if self.current_token_kind() == Some(&TokenKind::Identifier)
            && self.next_token_kind() == Some(&TokenKind::Colon)
        {
            Some(self.parse_external_label_clause()?)
        } else {
            None
        };
        let passing_mode = self.parse_optional_passing_mode()?;
        if passing_mode.is_some() && !self.current_token_can_start_primary_expression() {
            return Err(self.error_at_current(
                "expected an argument expression after `inout`",
                "this passing mode has no argument expression",
            ));
        }
        let expression = self.parse_expression()?;
        let start_span = label_clause
            .as_ref()
            .map(ExternalLabelClauseSyntax::span)
            .or_else(|| passing_mode.as_ref().map(PassingModeSyntax::span))
            .unwrap_or_else(|| expression.span());
        let span = span_between(start_span, expression.span());

        Ok(CallArgumentSyntax {
            span,
            label_clause,
            passing_mode,
            expression,
        })
    }

    /// Parses a function type after trivia-separated `Func (` has committed it.
    ///
    fn parse_function_type_expression(
        &mut self,
        boundary: ExpressionBoundary,
    ) -> Result<FunctionTypeExpressionSyntax, ParseError> {
        debug_assert!(self.current_tokens_begin_function_type());
        let func_token = self.expect_contextual_identifier("Func", "`Func`")?;
        let parameters = self.parse_function_type_parameter_list()?;
        let unsafe_token = if self.current_token_is_contextual_identifier("unsafe") {
            let unsafe_token = self.consume_current_token()?;
            if self.current_token_is_contextual_identifier("unsafe") {
                return Err(self.error_at_current(
                    "duplicate `unsafe` effect in function type",
                    "the unsafe effect was already written before this token",
                ));
            }
            Some(unsafe_token)
        } else {
            None
        };
        let arrow = self.expect_token_kind(TokenKind::Arrow, "`->` in function type")?;
        if !self.current_token_can_start_primary_expression() {
            return Err(self.error_at_current(
                "expected a result type after `->`",
                "this function type has no result type",
            ));
        }
        // The result extends to the boundary selected for the enclosing
        // expression. In particular, a function type used as a generic
        // argument must leave that argument list's closing `>` unconsumed.
        //
        let result_type = self.parse_type_ascription(boundary)?;
        let span = span_between(func_token.span(), result_type.span());

        Ok(FunctionTypeExpressionSyntax {
            span,
            func_token,
            parameters,
            unsafe_token,
            arrow,
            result_type,
        })
    }

    fn parse_function_type_parameter_list(
        &mut self,
    ) -> Result<FunctionTypeParameterListSyntax, ParseError> {
        let left_parenthesis = self.expect_token_kind(
            TokenKind::LeftParenthesis,
            "opening function-type parenthesis",
        )?;
        let mut parameters = Vec::new();
        let mut comma_tokens = Vec::new();

        if self.current_token_kind() != Some(&TokenKind::RightParenthesis) {
            loop {
                parameters.push(self.parse_function_type_parameter()?);
                if self.current_token_kind() != Some(&TokenKind::Comma) {
                    break;
                }
                comma_tokens.push(self.consume_current_token()?);
            }
        }

        let right_parenthesis = self.expect_token_kind(
            TokenKind::RightParenthesis,
            "closing function-type parenthesis",
        )?;
        let span = span_between(left_parenthesis.span(), right_parenthesis.span());

        Ok(FunctionTypeParameterListSyntax {
            span,
            left_parenthesis,
            parameters,
            comma_tokens,
            right_parenthesis,
        })
    }

    fn parse_function_type_parameter(&mut self) -> Result<FunctionTypeParameterSyntax, ParseError> {
        if self.current_token_kind() == Some(&TokenKind::Wildcard)
            && self.next_token_kind() == Some(&TokenKind::Colon)
        {
            return Err(self.error_at_current(
                "`_` cannot be used as a function-type parameter label",
                "an unlabeled function-type parameter is written as only its type",
            ));
        }

        let label_clause = if self.current_token_kind() == Some(&TokenKind::Identifier)
            && self.next_token_kind() == Some(&TokenKind::Colon)
        {
            Some(self.parse_external_label_clause()?)
        } else {
            None
        };
        let passing_mode = self.parse_optional_passing_mode()?;
        if !self.current_token_can_start_primary_expression() {
            let (message, label) = if passing_mode.is_some() {
                (
                    "expected a function-type parameter type after `inout`",
                    "this passing mode has no function-type parameter type",
                )
            } else {
                (
                    "expected a function-type parameter type",
                    "this parameter has no type expression",
                )
            };
            return Err(self.error_at_current(message, label));
        }
        let type_expression = self.parse_expression()?;
        let start_span = label_clause
            .as_ref()
            .map(ExternalLabelClauseSyntax::span)
            .or_else(|| passing_mode.as_ref().map(PassingModeSyntax::span))
            .unwrap_or_else(|| type_expression.span());
        let span = span_between(start_span, type_expression.span());

        Ok(FunctionTypeParameterSyntax {
            span,
            label_clause,
            passing_mode,
            type_expression,
        })
    }

    /// Parses the contextual marker for a non-default passing mode.
    ///
    /// `inout` is reserved only after declaration or function-type label syntax
    /// and after an optional call-argument label. Label parsing therefore runs
    /// first, preserving `inout:` as an ordinary external label. Returning a
    /// token-bearing syntax case leaves semantic availability and callable
    /// compatibility to later checking.
    ///
    fn parse_optional_passing_mode(&mut self) -> Result<Option<PassingModeSyntax>, ParseError> {
        if !self.current_token_is_contextual_identifier("inout") {
            return Ok(None);
        }

        self.consume_current_token()
            .map(PassingModeSyntax::Inout)
            .map(Some)
    }

    /// Consumes an identifier-shaped label and its colon without name semantics.
    ///
    fn parse_external_label_clause(&mut self) -> Result<ExternalLabelClauseSyntax, ParseError> {
        let label = self.expect_token_kind(TokenKind::Identifier, "external argument label")?;
        let colon = self.expect_token_kind(TokenKind::Colon, "`:` after external label")?;
        let span = span_between(label.span(), colon.span());

        Ok(ExternalLabelClauseSyntax { span, label, colon })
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

    fn parse_declaration_terminator(&mut self) -> Result<BodylessFormTerminatorSyntax, ParseError> {
        self.parse_bodyless_form_terminator(
            "expected declaration terminator",
            "expected `;`, a line break, a closing brace, or end of input",
        )
    }

    /// Parses a terminator whose declaration is admitted only at module scope.
    ///
    /// A right brace cannot end an import because imports are not members of a
    /// braced declaration context. Keeping that distinction here prevents the
    /// shared bodyless representation from widening import placement.
    fn parse_import_declaration_terminator(
        &mut self,
    ) -> Result<BodylessFormTerminatorSyntax, ParseError> {
        if self.current_token_kind() == Some(&TokenKind::Semicolon) {
            return self
                .consume_current_token()
                .map(BodylessFormTerminatorSyntax::Semicolon);
        }
        if self.is_at_end() || self.current_token_starts_line() {
            return Ok(BodylessFormTerminatorSyntax::Implicit);
        }

        Err(self.error_at_current(
            "expected import declaration terminator",
            "expected `;`, a line break, or end of input",
        ))
    }

    fn parse_precedence_clause_terminator(
        &mut self,
    ) -> Result<BodylessFormTerminatorSyntax, ParseError> {
        self.parse_bodyless_form_terminator(
            "expected precedence-clause terminator",
            "expected `;`, a line break, or the precedence group's closing brace",
        )
    }

    fn parse_interface_requirement_terminator(
        &mut self,
    ) -> Result<BodylessFormTerminatorSyntax, ParseError> {
        self.parse_bodyless_form_terminator(
            "expected interface requirement terminator",
            "expected `;`, a line break, or the interface's closing brace",
        )
    }

    fn parse_struct_field_terminator(
        &mut self,
    ) -> Result<BodylessFormTerminatorSyntax, ParseError> {
        self.parse_bodyless_form_terminator(
            "expected stored-field terminator",
            "expected `;`, a line break, or the struct body's closing brace",
        )
    }

    /// Parses the shared concrete terminator of one bodyless grammar form.
    ///
    /// Declarations, precedence clauses, and interface requirements expose the
    /// same explicit-semicolon versus implicit-boundary representation, but
    /// retain construct-specific diagnostics through the supplied wording.
    fn parse_bodyless_form_terminator(
        &mut self,
        message: &'static str,
        label: &'static str,
    ) -> Result<BodylessFormTerminatorSyntax, ParseError> {
        if self.current_token_kind() == Some(&TokenKind::Semicolon) {
            return self
                .consume_current_token()
                .map(BodylessFormTerminatorSyntax::Semicolon);
        }

        if self.is_at_end()
            || self.current_token_kind() == Some(&TokenKind::RightBrace)
            || self.current_token_starts_line()
        {
            return Ok(BodylessFormTerminatorSyntax::Implicit);
        }

        Err(self.error_at_current(message, label))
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
        ) || self.current_operator_fixity() == Some(OperatorFixity::Prefix)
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

        let construct = self
            .registry
            .construct_for(self.current_token_text()?, category)?;

        // A following assignment token makes the current identifier the
        // complete destination expression, even when its spelling can
        // introduce a statement in other shapes. This is what lets a local
        // named `let`, `var`, `if`, or `return` be assigned without reserving
        // those contextual words globally.
        if category == SyntaxCategory::Statement
            && self.next_token_kind() == Some(&TokenKind::Equals)
        {
            return None;
        }

        // Binding introducers are contextual identifiers. An immediate call,
        // member, operator, or ascription continuation therefore belongs to
        // the ordinary identifier-expression grammar (`var()`, `let.member`,
        // and so on), not to a malformed binding. Binding-shaped successors
        // still let the statement grammar claim the spelling and produce its
        // focused diagnostics.
        let trivia_separated_tuple_pattern = construct == SyntaxConstruct::BindingStatement
            && self.next_token_kind() == Some(&TokenKind::LeftParenthesis)
            && self.current_and_next_tokens_have_trivia_gap();
        if construct == SyntaxConstruct::BindingStatement
            && self.next_token_can_continue_identifier_expression()
            && !trivia_separated_tuple_pattern
        {
            return None;
        }

        // `while` is both an ordinary identifier and a statement introducer.
        // Probe both complete shapes before committing: a condition followed
        // by `{` selects the loop, while a complete identifier expression such
        // as `while(value)` remains an expression statement. If neither shape
        // succeeds, statement grammar owns the malformed loop diagnostic.
        if construct == SyntaxConstruct::WhileStatement
            && !self.current_tokens_begin_while_statement()
        {
            return None;
        }
        if construct == SyntaxConstruct::MatchStatement
            && !self.current_tokens_begin_match_statement()
        {
            return None;
        }

        Some(construct)
    }

    fn current_token_is_contextual_identifier(&self, spelling: &str) -> bool {
        self.current_token_kind() == Some(&TokenKind::Identifier)
            && self.current_token_text() == Some(spelling)
    }

    /// Reports whether statement lookahead sees the module-import token shape.
    ///
    /// `import` followed on the same line by a separate identifier cannot form
    /// an ordinary expression. Postfix, ascription, and assignment successors
    /// remain expression syntax, so this probe claims only the otherwise
    /// malformed `import ModuleName` shape for a placement-specific diagnostic.
    fn current_tokens_begin_import_declaration_shape(&self) -> bool {
        if !self.current_token_is_contextual_identifier("import")
            || self.next_token_kind() == Some(&TokenKind::Equals)
            || self.next_token_can_continue_identifier_expression()
        {
            return false;
        }

        !self.next_token_starts_line() && self.next_token_kind() == Some(&TokenKind::Identifier)
    }

    /// Builds the common diagnostic for an import-shaped invalid placement.
    fn get_import_declaration_outside_module_error(&self) -> ParseError {
        self.error_at_current(
            "`import` declarations are only allowed at module scope",
            "move this import to the surrounding module",
        )
    }

    /// Builds the common diagnostic for a foreign head in a nested declaration context.
    fn get_foreign_declaration_outside_module_error(&self) -> ParseError {
        self.error_at_current(
            "foreign function declarations are only allowed at module scope",
            "move this foreign declaration to its module root",
        )
    }

    /// Returns fixity for the current symbolic token or surviving fragment.
    ///
    /// A generic parser can consume a leading `>` from a maximal-munch token
    /// such as `>+` and leave `+` as the next ordinary operator occurrence.
    /// Fragment-aware classification treats the consumed closer as its
    /// token-like left neighbor instead of reusing the whole token's spacing.
    fn current_operator_fixity(&self) -> Option<OperatorFixity> {
        if let Some(fragment) = &self.pending_token_fragment {
            if fragment.kind() != &TokenKind::Operator {
                return None;
            }
            return self
                .lexed_code_block
                .operator_suffix_fixity_after_leading_angles(
                    fragment.origin().lexical_token_index(),
                    fragment.origin().fragment_start(),
                );
        }
        if self.cursor >= self.range.end() {
            return None;
        }
        self.lexed_code_block.operator_fixity(self.cursor)
    }

    /// Builds the selected-subset diagnostic for a classified non-infix form.
    fn unsupported_operator_expression_error(&self, fixity: OperatorFixity) -> ParseError {
        let fixity_name = match fixity {
            OperatorFixity::Prefix => "prefix",
            OperatorFixity::Postfix => "postfix",
            OperatorFixity::Infix => {
                unreachable!("infix occurrences are admitted by the expression parser")
            }
        };
        self.error_at_current(
            format!("{fixity_name} operator expressions are not implemented yet"),
            format!("this operator has {fixity_name} fixity"),
        )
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
    /// selected. External-label parsers instead classify label position first
    /// and deliberately bypass this user-binding restriction.
    ///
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

    /// Reports whether `unsafe` begins the exact-call prefix form.
    ///
    /// Like trivia-separated `Func (`, the gap distinguishes special syntax
    /// from a call through a same-named value: `unsafe()` remains ordinary
    /// postfix syntax. Unlike a function type, the prefix may otherwise be
    /// confused with a complete bare-identifier statement, so its operand must
    /// begin on the same line. The exact parser then requires the completed
    /// postfix operand to be a call and owns the focused malformed-form
    /// diagnostic.
    fn current_tokens_begin_unsafe_call(&self) -> bool {
        if self.pending_token_fragment.is_some()
            || !self.current_token_is_contextual_identifier("unsafe")
            || self.next_token_starts_line()
            || !self.current_and_next_tokens_have_trivia_gap()
        {
            return false;
        }

        matches!(
            self.next_token_kind(),
            Some(
                TokenKind::Identifier
                    | TokenKind::IntegerLiteral
                    | TokenKind::StringLiteral
                    | TokenKind::LeftParenthesis
                    | TokenKind::LeftBracket
            )
        )
    }

    /// Reports whether contextual `Array` commits to bracket type syntax.
    ///
    /// Unlike `Func`, trivia is not a discriminator. Both `Array[N] T` and
    /// `Array [N] T` reserve the bracket interpretation, while an `Array`
    /// identifier not immediately followed by the bracket token remains an
    /// ordinary expression.
    fn current_tokens_begin_array_type(&self) -> bool {
        self.pending_token_fragment.is_none()
            && self.current_token_is_contextual_identifier("Array")
            && self.next_token_kind() == Some(&TokenKind::LeftBracket)
    }

    /// Reports whether `Func` and `(` select the function-type special form.
    ///
    /// The required trivia gap keeps `Func(...)` available as an ordinary call
    /// through a user-defined value named `Func`. Comparing source offsets is
    /// intentionally independent of trivia ownership: spaces and comments can
    /// be attached to either neighboring lexical token without changing this
    /// grammatical distinction.
    ///
    fn current_tokens_begin_function_type(&self) -> bool {
        if self.pending_token_fragment.is_some()
            || !self.current_token_is_contextual_identifier("Func")
            || self.next_token_kind() != Some(&TokenKind::LeftParenthesis)
        {
            return false;
        }

        self.current_and_next_tokens_have_trivia_gap()
    }

    /// Reports whether source trivia separates the current and next raw tokens.
    ///
    /// This comparison deliberately does not inspect which neighboring token
    /// owns the trivia. Spaces and comments select contextual prefix syntax
    /// solely by occupying source text between the two token spans.
    fn current_and_next_tokens_have_trivia_gap(&self) -> bool {
        if self.pending_token_fragment.is_some() || self.cursor + 1 >= self.range.end() {
            return false;
        }
        let current = self.lexed_code_block.tokens()[self.cursor]
            .raw_token()
            .span();
        let next = self.lexed_code_block.tokens()[self.cursor + 1]
            .raw_token()
            .span();
        current.end().offset() < next.start().offset()
    }

    /// Reports whether the next token can extend the current identifier.
    fn next_token_can_continue_identifier_expression(&self) -> bool {
        matches!(
            self.next_token_kind(),
            Some(TokenKind::LeftParenthesis | TokenKind::Dot | TokenKind::Operator)
        ) || self.next_token_is_contextual_identifier("as")
    }

    /// Reports whether the current `let` begins a binding-shaped condition.
    ///
    /// `let` remains an ordinary identifier in conditions such as `let()`.
    /// Probing the shared recursive pattern grammar distinguishes that call from
    /// the currently deferred `let pattern = initializer` surface without
    /// reserving the spelling or maintaining a second pattern approximation.
    fn current_tokens_begin_binding_condition(&self) -> bool {
        if !self.current_token_is_contextual_identifier("let") {
            return false;
        }

        let mut probe = self.clone();
        probe
            .consume_current_token()
            .expect("a classified let introducer must be consumable");
        probe.parse_binding_pattern().is_ok()
            && probe.current_token_kind() == Some(&TokenKind::Equals)
    }

    /// Reports whether the remaining tokens complete a `while` statement head.
    ///
    /// This parser state begins immediately after a contextual `while`. A
    /// successful ordinary condition followed by `{` proves the loop shape;
    /// otherwise the consumed spelling remains eligible for ordinary postfix
    /// syntax such as a call or type ascription.
    fn current_tokens_finish_while_statement_head(&self) -> bool {
        let mut probe = self.clone();
        probe
            .parse_statement_condition(StatementConditionHead::While)
            .is_ok()
            && probe.current_token_kind() == Some(&TokenKind::LeftBrace)
    }

    /// Distinguishes a `while` statement head from an identifier expression.
    ///
    /// A parenthesized loop condition and a call through a function named
    /// `while` share the same token prefix. Speculative parsing uses the real
    /// expression and terminator grammars instead of approximating either one
    /// with punctuation lookahead. The probes mutate only cloned parser state,
    /// so the selected parse still consumes every source token exactly once.
    fn current_tokens_begin_while_statement(&self) -> bool {
        debug_assert!(self.current_token_is_contextual_identifier("while"));

        let mut condition_probe = self.clone();
        condition_probe
            .consume_current_token()
            .expect("a classified while introducer must be consumable");
        if condition_probe.current_tokens_finish_while_statement_head() {
            return true;
        }

        let mut expression_probe = self.clone();
        expression_probe
            .parse_expression_or_assignment_statement()
            .is_err()
    }

    /// Reports whether the remaining tokens complete a match head.
    ///
    /// This parser begins immediately after the contextual `match`. Parsing the
    /// real expression grammar through the following `{` keeps a parenthesized
    /// scrutinee distinct from an ordinary call whose spelling is `match(...)`.
    fn current_tokens_finish_match_head(&self) -> bool {
        let mut probe = self.clone();
        probe.parse_expression().is_ok()
            && probe.current_token_kind() == Some(&TokenKind::LeftBrace)
    }

    /// Distinguishes a statement match from an ordinary identifier expression.
    fn current_tokens_begin_match_statement(&self) -> bool {
        debug_assert!(self.current_token_is_contextual_identifier("match"));

        let mut scrutinee_probe = self.clone();
        scrutinee_probe
            .consume_current_token()
            .expect("a classified match introducer must be consumable");
        if scrutinee_probe.current_tokens_finish_match_head() {
            return true;
        }

        let mut expression_probe = self.clone();
        expression_probe
            .parse_expression_or_assignment_statement()
            .is_err()
    }

    /// Reports whether expression grammar should claim contextual `match`.
    fn current_tokens_begin_match_expression(&self) -> bool {
        if !self.current_token_is_contextual_identifier("match") {
            return false;
        }

        let mut probe = self.clone();
        probe
            .consume_current_token()
            .expect("a classified match introducer must be consumable");
        probe.current_tokens_finish_match_head()
    }

    /// Recognizes a structural arm boundary without reserving ordinary calls.
    fn current_tokens_begin_match_arm_head(&self) -> bool {
        if !matches!(self.current_token_text(), Some("case" | "default")) {
            return false;
        }

        let mut probe = self.clone();
        probe.parse_match_arm_head().is_ok()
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

    /// Reports whether the next unsplit token begins after a line break.
    fn next_token_starts_line(&self) -> bool {
        if self.pending_token_fragment.is_some() {
            return false;
        }
        let Some(next_cursor) = self.cursor.checked_add(1) else {
            return false;
        };
        if next_cursor >= self.range.end() {
            return false;
        }

        self.lexed_code_block.tokens()[next_cursor]
            .leading_trivia()
            .iter()
            .any(|trivia| trivia_starts_line(self.lexed_code_block, *trivia))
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

/// Reports whether a quoted string spelling contains an interpolation opener.
///
/// The lexer keeps the complete literal in one token and treats every
/// backslash plus successor as an escaped pair. Consequently an opening
/// parenthesis begins interpolation exactly when preceded by an odd run of
/// backslashes: paired backslashes denote literal backslashes, while the final
/// unpaired slash claims `\(`. Byte scanning is sufficient because both marker
/// characters are ASCII and cannot occur inside a UTF-8 continuation byte.
fn string_literal_contains_interpolation(spelling: &str) -> bool {
    debug_assert!(spelling.starts_with('"') && spelling.ends_with('"'));

    let bytes = spelling.as_bytes();
    let mut cursor = 1;
    let content_end = bytes.len().saturating_sub(1);
    while cursor < content_end {
        if bytes[cursor] != b'\\' {
            cursor += 1;
            continue;
        }

        let slash_run_start = cursor;
        while cursor < content_end && bytes[cursor] == b'\\' {
            cursor += 1;
        }
        let slash_count = cursor - slash_run_start;
        if slash_count % 2 == 1 && cursor < content_end && bytes[cursor] == b'(' {
            return true;
        }
    }

    false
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

fn resolved_struct_body_scrap_reference_not_found_error(
    reference_code_block_index: usize,
    reference: &ScrapReferenceSyntax,
) -> ParseError {
    let diagnostic = Diagnostic::new(
        Severity::Error,
        "resolved scrap graph does not contain this struct-body reference",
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

fn resolved_enum_body_scrap_reference_not_found_error(
    reference_code_block_index: usize,
    reference: &ScrapReferenceSyntax,
) -> ParseError {
    let diagnostic = Diagnostic::new(
        Severity::Error,
        "resolved scrap graph does not contain this enum-body reference",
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
            call.arguments()[0].expression(),
            ExpressionSyntax::StringLiteral(_)
        ));
        assert!(matches!(
            call.arguments()[1].expression(),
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
        let BindingPatternKindSyntax::Identifier(identifier) = binding.pattern().kind() else {
            panic!("binding pattern should retain its identifier");
        };

        assert_eq!(identifier.text(), "let");
    }

    #[test]
    fn nonempty_arrays_share_the_structural_literal_boundary() {
        let module = parse_source("func main() { let _ = [1]\n}\n").unwrap();
        let DeclarationSyntax::Function(function) = &module.declarations()[0] else {
            panic!("module declaration should be a function");
        };
        let StatementSyntax::Binding(binding) = &function.body().statements()[0] else {
            panic!("function body statement should be a binding");
        };
        let ExpressionSyntax::ArrayLiteral(array) = binding.initializer() else {
            panic!("the initializer should retain one unified Array literal");
        };

        assert_eq!(array.elements().len(), 1);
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

        assert_eq!(left.internal_name().text(), "left");
        assert_eq!(left.colon().unwrap().text(), ":");
        let Some(ExpressionSyntax::Identifier(left_type)) = left.type_expression() else {
            panic!("the left parameter type should be an identifier expression");
        };
        assert_eq!(left_type.name().text(), "Int32");
        assert_eq!(right.internal_name().text(), "right");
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
