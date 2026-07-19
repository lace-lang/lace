//! Program-owned declaration identity, content, and lexical lookup.
//!
//! A declaration's spelling is a lookup key and useful diagnostic text, but it
//! is not the declaration.  This module inventories each declaration into two
//! related identities: a [`DeclBinding`] for the logical declaration, named or
//! anonymous, and one or more [`DeclContent`] layers for what that declaration
//! denotes. A generic declaration has one programmer-visible binding whose
//! generic content wraps function, record, or protocol content. Its parameters
//! are separate bindings arranged in persistent prefix scopes, so the frozen
//! inventory records telescope visibility without relying on checking order.
//! A function's runtime parameters are likewise separate bindings, but they
//! share one body scope because they become visible together when checking the
//! function body.
//!
//! The inventory is intentionally not a semantic query engine.  It is frozen
//! before checking and supplies stable keys to the demand-driven facts retained
//! by the adjacent semantic database.

use std::collections::HashMap;
use std::error::Error;
use std::fmt;

use lace_source::Span;
use lace_syntax::{AliasDeclarationSyntax, FunctionDeclarationSyntax};

use crate::{
    CheckedTypeTerm, CompileTimeNormalForm, DeclBindingID, DeclContentID, ScopeID,
    SemanticProgramID, SubstitutionEnvironmentID, SyntaxID, TypeStore,
};

/// Source information for an indexed syntax occurrence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SourceSyntaxOrigin {
    code_block_index: usize,
    span: Span,
}

impl SourceSyntaxOrigin {
    /// Returns the document-local code-block index containing the occurrence.
    pub fn code_block_index(self) -> usize {
        self.code_block_index
    }

    /// Returns the source span covered by the occurrence.
    pub fn span(self) -> Span {
        self.span
    }
}

/// The source-level construct represented by an indexed syntax occurrence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IndexedSyntaxKind {
    /// An alias declaration occurrence.
    AliasDeclaration,
    /// A function declaration occurrence.
    FunctionDeclaration,
    /// One parameter occurrence in a generic declaration's telescope.
    GenericParameter,
    /// One runtime parameter occurrence in a function declaration.
    FunctionParameter,
}

/// Durable origin data for one syntax occurrence indexed during checking.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IndexedSyntax {
    origin: SourceSyntaxOrigin,
    kind: IndexedSyntaxKind,
}

impl IndexedSyntax {
    /// Returns the source coordinate information kept for diagnostics.
    pub fn origin(self) -> SourceSyntaxOrigin {
        self.origin
    }

    /// Returns the kind of syntax occurrence that was indexed.
    pub fn kind(self) -> IndexedSyntaxKind {
        self.kind
    }
}

/// The syntax domain and root scope used while indexing one declaration tree.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SyntaxDeclarationSite {
    /// Syntax supplied by a checked source module.
    Source { code_block_index: usize },
    /// Syntax supplied by the language prelude.
    #[allow(
        dead_code,
        reason = "the prelude indexing path is established before the embedded prelude is parsed"
    )]
    Prelude { code_block_index: usize },
}

impl SyntaxDeclarationSite {
    fn code_block_index(self) -> usize {
        match self {
            Self::Source { code_block_index } | Self::Prelude { code_block_index } => {
                code_block_index
            }
        }
    }

    fn origin(self, syntax: SyntaxID) -> DeclOrigin {
        match self {
            Self::Source { .. } => DeclOrigin::Source(syntax),
            Self::Prelude { .. } => DeclOrigin::Prelude(syntax),
        }
    }

    fn declaration_scope(self, declarations: &DeclarationIndex) -> ScopeID {
        match self {
            Self::Source { .. } => declarations.module_scope,
            Self::Prelude { .. } => declarations.prelude_scope,
        }
    }
}

/// A declaration name, kept distinct from the declaration identity it labels.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclName {
    /// A declaration with a spelling that can participate in lexical lookup.
    Named(NamedDeclName),
    /// A declaration that retains identity without introducing a lookup key.
    Anonymous,
}

impl DeclName {
    fn named(text: impl Into<String>, written_span: Option<Span>) -> Self {
        Self::Named(NamedDeclName::new(text, written_span))
    }

    /// Returns the lookup spelling, or `None` for an anonymous declaration.
    pub fn text(&self) -> Option<&str> {
        match self {
            Self::Named(name) => Some(name.text()),
            Self::Anonymous => None,
        }
    }

    /// Returns the written name span when syntax supplied one.
    pub fn written_span(&self) -> Option<Span> {
        match self {
            Self::Named(name) => name.written_span(),
            Self::Anonymous => None,
        }
    }
}

/// The spelling and optional source location of one named declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NamedDeclName {
    text: String,
    written_span: Option<Span>,
}

impl NamedDeclName {
    fn new(text: impl Into<String>, written_span: Option<Span>) -> Self {
        Self {
            text: text.into(),
            written_span,
        }
    }

    /// Returns the spelling used for lexical lookup.
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Returns the span of the written spelling, when one exists.
    pub fn written_span(&self) -> Option<Span> {
        self.written_span
    }
}

/// The compiler operation responsible for one synthesized declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SynthesizedDeclRole {
    /// The implicit `This` parameter that turns an interface into a protocol.
    InterfaceThisParameter,
}

/// Provenance for a declaration synthesized beneath another declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SynthesizedDeclOrigin {
    parent: DeclBindingID,
    role: SynthesizedDeclRole,
    diagnostic_anchor: Option<Span>,
}

impl SynthesizedDeclOrigin {
    #[allow(
        dead_code,
        reason = "synthesis provenance is exercised before interface indexing calls it"
    )]
    fn new(
        parent: DeclBindingID,
        role: SynthesizedDeclRole,
        diagnostic_anchor: Option<Span>,
    ) -> Self {
        Self {
            parent,
            role,
            diagnostic_anchor,
        }
    }

    /// Returns the same-program declaration that caused synthesis.
    pub fn parent(self) -> DeclBindingID {
        self.parent
    }

    /// Returns the explicit compiler role that caused synthesis.
    pub fn role(self) -> SynthesizedDeclRole {
        self.role
    }

    /// Returns the source location suitable for explaining the synthesis.
    pub fn diagnostic_anchor(self) -> Option<Span> {
        self.diagnostic_anchor
    }
}

/// Describes how a declaration entered the semantic program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeclOrigin {
    /// The declaration was introduced by user source syntax.
    Source(SyntaxID),
    /// The declaration was introduced by Lace prelude syntax.
    Prelude(SyntaxID),
    /// The declaration was synthesized by the compiler beneath another one.
    Synthesized(SynthesizedDeclOrigin),
    /// The declaration is part of the compiler's irreducible semantic kernel.
    Kernel,
}

/// One logical declaration, with optional lexical lookup participation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclBinding {
    origin: DeclOrigin,
    name: DeclName,
    containing_scope: ScopeID,
    outermost_content: DeclContentID,
}

impl DeclBinding {
    /// Returns where this declaration came from.
    pub fn origin(&self) -> DeclOrigin {
        self.origin
    }

    /// Returns the declaration's explicit named or anonymous state.
    pub fn name(&self) -> &DeclName {
        &self.name
    }

    /// Returns the lexical scope that owns this binding.
    pub fn containing_scope(&self) -> ScopeID {
        self.containing_scope
    }

    /// Returns the content denoted by an unspecialized use of this binding.
    pub fn outermost_content(&self) -> DeclContentID {
        self.outermost_content
    }
}

/// One semantic layer belonging to a logical declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclContent {
    binding: DeclBindingID,
    outer_content: Option<DeclContentID>,
    kind: DeclContentKind,
}

impl DeclContent {
    /// Returns the one logical declaration that owns this layer.
    pub fn binding(&self) -> DeclBindingID {
        self.binding
    }

    /// Returns the generic or other content layer enclosing this layer.
    pub fn outer_content(&self) -> Option<DeclContentID> {
        self.outer_content
    }

    /// Returns the semantic kind of this content layer.
    pub fn kind(&self) -> &DeclContentKind {
        &self.kind
    }
}

/// Semantic-content forms represented by the first declaration index.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclContentKind {
    /// A transparent alias whose value is computed by a semantic query.
    Alias(AliasDeclContent),
    /// A function declaration's concrete callable content.
    Function(FunctionDeclContent),
    /// One runtime parameter introduced by function content.
    FunctionParameter(FunctionParameterDeclContent),
    /// A generic binder layer wrapping another content layer.
    Generic(GenericDeclContent),
    /// One typed compile-time parameter introduced by generic content.
    GenericParameter(GenericParameterDeclContent),
    /// A type supplied by the compiler's semantic kernel.
    BuiltinType(BuiltinTypeDeclContent),
}

/// Concrete content for a transparent compile-time alias.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AliasDeclContent;

/// Concrete function content and the runtime bindings visible in its body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionDeclContent {
    parameters: Vec<DeclBindingID>,
    body_scope: ScopeID,
}

impl FunctionDeclContent {
    /// Returns runtime parameter bindings in declaration order.
    pub fn parameters(&self) -> &[DeclBindingID] {
        &self.parameters
    }

    /// Returns the lexical scope used to check this function's body.
    ///
    /// Every runtime parameter is visible in this one scope. Its parent is the
    /// completed generic telescope for a generic function and the enclosing
    /// declaration scope for an ordinary function.
    pub fn body_scope(&self) -> ScopeID {
        self.body_scope
    }
}

/// Concrete content for one runtime parameter of a function declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FunctionParameterDeclContent {
    function_content: DeclContentID,
    ordinal: usize,
}

impl FunctionParameterDeclContent {
    /// Returns the concrete function content that owns this parameter.
    pub fn function_content(self) -> DeclContentID {
        self.function_content
    }

    /// Returns the parameter's zero-based position in its function signature.
    pub fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// A generic layer shared by every declaration form that can be generic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericDeclContent {
    parameters: Vec<DeclBindingID>,
    parameter_scope: ScopeID,
    inner_content: DeclContentID,
}

impl GenericDeclContent {
    /// Returns typed compile-time parameter bindings in declaration order.
    pub fn parameters(&self) -> &[DeclBindingID] {
        &self.parameters
    }

    /// Returns the scope in which every parameter is visible.
    ///
    /// Each parameter annotation is checked in an earlier prefix scope stored
    /// on its [`GenericParameterDeclContent`]. The final scope is therefore the
    /// correct starting point for checking the wrapped declaration.
    pub fn parameter_scope(&self) -> ScopeID {
        self.parameter_scope
    }

    /// Returns the concrete content wrapped by this generic layer.
    pub fn inner_content(&self) -> DeclContentID {
        self.inner_content
    }
}

/// Concrete content for one binding in a generic declaration's telescope.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GenericParameterDeclContent {
    generic_content: DeclContentID,
    ordinal: usize,
    annotation_scope: ScopeID,
}

impl GenericParameterDeclContent {
    /// Returns the generic content that owns this parameter.
    pub fn generic_content(self) -> DeclContentID {
        self.generic_content
    }

    /// Returns the parameter's zero-based position in its telescope.
    pub fn ordinal(self) -> usize {
        self.ordinal
    }

    /// Returns the prefix scope used to check this parameter's annotation.
    ///
    /// The scope contains all earlier binders and excludes this binder and all
    /// later binders.
    pub fn annotation_scope(self) -> ScopeID {
        self.annotation_scope
    }
}

/// Stable identities allocated for one indexed source function.
///
/// A non-generic function exposes its function content directly. A generic
/// function instead exposes an outer generic layer, while `function_content`
/// deliberately identifies the wrapped callable definition. Keeping both
/// identities explicit prevents semantic queries from rediscovering the
/// content relationship through syntax or names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct IndexedFunctionDeclaration {
    binding: DeclBindingID,
    exposed_content: DeclContentID,
    function_content: DeclContentID,
    generic_content: Option<DeclContentID>,
    signature_scope: ScopeID,
}

impl IndexedFunctionDeclaration {
    pub(crate) fn binding(self) -> DeclBindingID {
        self.binding
    }

    pub(crate) fn exposed_content(self) -> DeclContentID {
        self.exposed_content
    }

    pub(crate) fn function_content(self) -> DeclContentID {
        self.function_content
    }

    pub(crate) fn generic_content(self) -> Option<DeclContentID> {
        self.generic_content
    }

    pub(crate) fn signature_scope(self) -> ScopeID {
        self.signature_scope
    }
}

/// Compiler-known type content introduced through the ordinary declaration graph.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BuiltinTypeDeclContent {
    checked_type: CheckedTypeTerm,
}

impl BuiltinTypeDeclContent {
    /// Returns the checked type term represented by this declaration.
    pub fn checked_type(self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// A declaration-content selection under an interned specialization context.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DeclRef {
    content: DeclContentID,
    substitutions: SubstitutionEnvironmentID,
}

impl DeclRef {
    pub(crate) fn new(content: DeclContentID, substitutions: SubstitutionEnvironmentID) -> Self {
        Self {
            content,
            substitutions,
        }
    }

    /// Returns the selected declaration-content layer.
    pub fn content(self) -> DeclContentID {
        self.content
    }

    /// Returns the environment supplying enclosing generic arguments.
    pub fn substitutions(self) -> SubstitutionEnvironmentID {
        self.substitutions
    }
}

/// One canonical generic-substitution context owned by a checked program.
///
/// A frame records one application of an exact generic declaration reference.
/// Its parent is both the environment in which that generic was selected and
/// the context used to interpret every normalized argument. Consequently the
/// pair `(generic content, parent environment)` identifies the binder being
/// applied; neither its source name nor its unqualified content identity is a
/// sufficient substitute.
///
/// Environments form persistent chains. Specializing nested declarations
/// appends frames without copying or erasing substitutions for outer binders.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum SubstitutionEnvironment {
    /// The unique context containing no generic applications.
    Empty,
    /// One generic application appended to an enclosing context.
    Frame {
        /// The enclosing specialization context.
        parent: SubstitutionEnvironmentID,
        /// The exact generic content reference being applied.
        generic: DeclRef,
        /// Canonical arguments in generic-parameter declaration order.
        arguments: Box<[CompileTimeNormalForm]>,
    },
}

impl SubstitutionEnvironment {
    /// Returns whether this environment supplies no specialization layers.
    pub fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    /// Returns the less-specialized enclosing environment, when present.
    pub fn parent(&self) -> Option<SubstitutionEnvironmentID> {
        match self {
            Self::Empty => None,
            Self::Frame { parent, .. } => Some(*parent),
        }
    }

    /// Returns the exact generic declaration reference applied by this frame.
    ///
    /// The reference includes the frame's parent environment. It therefore
    /// distinguishes two applications of the same content nested beneath
    /// distinct outer specializations.
    pub fn generic(&self) -> Option<DeclRef> {
        match self {
            Self::Empty => None,
            Self::Frame { generic, .. } => Some(*generic),
        }
    }

    /// Returns canonical arguments in generic-parameter declaration order.
    ///
    /// The empty environment has no arguments. For a frame, the slice length
    /// is exactly the arity of [`Self::generic`].
    pub fn arguments(&self) -> &[CompileTimeNormalForm] {
        match self {
            Self::Empty => &[],
            Self::Frame { arguments, .. } => arguments,
        }
    }

    /// Returns the number of generic arguments introduced by this frame.
    pub fn argument_count(&self) -> usize {
        self.arguments().len()
    }
}

/// Why declaration content could not be paired with a specialization context.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeclarationSelectionError {
    /// The content ID is foreign to this declaration index or out of bounds.
    UnknownContent { content: DeclContentID },
    /// The environment ID is foreign to this declaration index or out of bounds.
    UnknownSubstitutionEnvironment {
        environment: SubstitutionEnvironmentID,
    },
}

impl fmt::Display for DeclarationSelectionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownContent { content } => write!(
                formatter,
                "declaration content {content:?} does not belong to this program"
            ),
            Self::UnknownSubstitutionEnvironment { environment } => write!(
                formatter,
                "substitution environment {environment:?} does not belong to this program"
            ),
        }
    }
}

impl Error for DeclarationSelectionError {}

/// A violated precondition of specialization-environment construction or use.
///
/// The public specialization layer retains this representation-level failure
/// as a structured source beneath its semantic error and diagnostic vocabulary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SubstitutionEnvironmentError {
    /// A declaration reference does not resolve in this declaration index.
    UnknownGenericReference { generic: DeclRef },
    /// The referenced content is valid but is not a generic binder.
    ExpectedGenericContent { generic: DeclRef },
    /// The argument list does not match the binder's declared arity.
    WrongArgumentCount {
        generic: DeclRef,
        expected: usize,
        actual: usize,
    },
    /// The active environment does not resolve in this declaration index.
    UnknownEnvironment {
        environment: SubstitutionEnvironmentID,
    },
    /// A prospective parameter reference does not resolve in this index.
    UnknownParameterReference { parameter: DeclRef },
    /// The referenced content is valid but is not a generic parameter.
    ExpectedGenericParameterContent { parameter: DeclRef },
}

impl fmt::Display for SubstitutionEnvironmentError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownGenericReference { generic } => write!(
                formatter,
                "generic declaration reference {generic:?} does not belong to this program"
            ),
            Self::ExpectedGenericContent { generic } => write!(
                formatter,
                "declaration reference {generic:?} does not select generic content"
            ),
            Self::WrongArgumentCount {
                generic,
                expected,
                actual,
            } => write!(
                formatter,
                "generic declaration reference {generic:?} expects {expected} arguments but received {actual}"
            ),
            Self::UnknownEnvironment { environment } => write!(
                formatter,
                "substitution environment {environment:?} does not belong to this program"
            ),
            Self::UnknownParameterReference { parameter } => write!(
                formatter,
                "generic-parameter reference {parameter:?} does not belong to this program"
            ),
            Self::ExpectedGenericParameterContent { parameter } => write!(
                formatter,
                "declaration reference {parameter:?} does not select generic-parameter content"
            ),
        }
    }
}

impl Error for SubstitutionEnvironmentError {}

/// One declaration found by a structured lookup operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LookupCandidate {
    declaration: DeclRef,
    contributing_scope: ScopeID,
}

impl LookupCandidate {
    /// Returns the declaration found by lookup.
    pub fn declaration(self) -> DeclRef {
        self.declaration
    }

    /// Returns the scope that contributed this candidate.
    pub fn contributing_scope(self) -> ScopeID {
        self.contributing_scope
    }
}

/// Several same-name declarations retained for contextual selection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OverloadSet {
    candidates: Vec<LookupCandidate>,
}

impl OverloadSet {
    /// Returns every declaration candidate in deterministic indexing order.
    ///
    /// This order exists for reproducible diagnostics.  It confers no semantic
    /// preference between candidates.
    pub fn candidates(&self) -> &[LookupCandidate] {
        &self.candidates
    }
}

/// The result of lexical lookup for one name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NameLookup {
    /// No visible declaration has the requested name.
    NotFound,
    /// Exactly one declaration has the requested name.
    Unique(LookupCandidate),
    /// Several declarations share the requested name.
    Overloaded(OverloadSet),
}

/// One lexical scope and its same-name declaration buckets.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Scope {
    parent: Option<ScopeID>,
    names: HashMap<String, Vec<DeclBindingID>>,
}

impl Scope {
    /// Returns the lexically enclosing scope, if any.
    pub fn parent(&self) -> Option<ScopeID> {
        self.parent
    }
}

/// Append-only program inventory that gives semantic IDs their meaning.
#[derive(Debug, Eq, PartialEq)]
pub struct DeclarationIndex {
    program: SemanticProgramID,
    syntaxes: Vec<IndexedSyntax>,
    scopes: Vec<Scope>,
    bindings: Vec<DeclBinding>,
    contents: Vec<DeclContent>,
    substitution_environments: Vec<SubstitutionEnvironment>,
    substitution_environment_ids: HashMap<SubstitutionEnvironment, SubstitutionEnvironmentID>,
    kernel_scope: ScopeID,
    prelude_scope: ScopeID,
    module_scope: ScopeID,
    empty_substitutions: SubstitutionEnvironmentID,
}

impl DeclarationIndex {
    pub(crate) fn new(program: SemanticProgramID, types: &TypeStore) -> Self {
        let empty_substitutions = SubstitutionEnvironmentID::new(program, 0);
        let mut substitution_environment_ids = HashMap::new();
        let previous = substitution_environment_ids
            .insert(SubstitutionEnvironment::Empty, empty_substitutions);
        debug_assert!(previous.is_none(), "the empty environment is inserted once");

        let mut index = Self {
            program,
            syntaxes: Vec::new(),
            scopes: Vec::new(),
            bindings: Vec::new(),
            contents: Vec::new(),
            substitution_environments: vec![SubstitutionEnvironment::Empty],
            substitution_environment_ids,
            kernel_scope: ScopeID::new(program, 0),
            prelude_scope: ScopeID::new(program, 0),
            module_scope: ScopeID::new(program, 0),
            empty_substitutions,
        };

        let kernel_scope = index.allocate_scope(None);
        let prelude_scope = index.allocate_scope(Some(kernel_scope));
        let module_scope = index.allocate_scope(Some(prelude_scope));
        index.kernel_scope = kernel_scope;
        index.prelude_scope = prelude_scope;
        index.module_scope = module_scope;
        index.allocate_kernel_type("Type", types.type_classifier());
        index.allocate_kernel_type("Int", types.int());
        index.allocate_kernel_type("Int32", types.int32());

        index
    }

    /// Returns whether this inventory belongs to the given semantic revision.
    pub(crate) fn belongs_to_program(&self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the compiler-kernel scope enclosing the prelude.
    pub fn kernel_scope(&self) -> ScopeID {
        self.kernel_scope
    }

    /// Returns the Lace-prelude scope between the kernel and module scopes.
    pub fn prelude_scope(&self) -> ScopeID {
        self.prelude_scope
    }

    /// Returns the unordered declaration scope shared by this program's chunks.
    pub fn module_scope(&self) -> ScopeID {
        self.module_scope
    }

    /// Returns an indexed syntax occurrence, rejecting IDs from another owner.
    pub fn syntax(&self, id: SyntaxID) -> Option<&IndexedSyntax> {
        id.belongs_to(self.program)
            .then(|| self.syntaxes.get(id.index()))
            .flatten()
    }

    /// Returns an indexed scope, rejecting IDs from another owner.
    pub fn scope(&self, id: ScopeID) -> Option<&Scope> {
        id.belongs_to(self.program)
            .then(|| self.scopes.get(id.index()))
            .flatten()
    }

    /// Returns an indexed logical binding, rejecting IDs from another owner.
    pub fn binding(&self, id: DeclBindingID) -> Option<&DeclBinding> {
        id.belongs_to(self.program)
            .then(|| self.bindings.get(id.index()))
            .flatten()
    }

    /// Returns indexed declaration content, rejecting IDs from another owner.
    pub fn content(&self, id: DeclContentID) -> Option<&DeclContent> {
        id.belongs_to(self.program)
            .then(|| self.contents.get(id.index()))
            .flatten()
    }

    /// Recovers the authoritative logical binding for one content layer.
    pub fn binding_for_content(&self, content: DeclContentID) -> Option<&DeclBinding> {
        let binding = self.content(content)?.binding();
        self.binding(binding)
    }

    /// Recovers the authoritative logical binding for a complete reference.
    pub fn binding_for_reference(&self, declaration: DeclRef) -> Option<&DeclBinding> {
        self.contains_reference(declaration)
            .then(|| self.binding_for_content(declaration.content()))
            .flatten()
    }

    /// Returns the full written declaration span, when syntax supplied one.
    pub fn declaration_span_for_binding(&self, binding: DeclBindingID) -> Option<Span> {
        let syntax = match self.binding(binding)?.origin() {
            DeclOrigin::Source(syntax) | DeclOrigin::Prelude(syntax) => syntax,
            DeclOrigin::Synthesized(_) | DeclOrigin::Kernel => return None,
        };

        self.syntax(syntax).map(|syntax| syntax.origin().span())
    }

    /// Returns the best source anchor for a diagnostic about one binding.
    ///
    /// A synthesized binding first uses its explicit anchor and otherwise
    /// inherits its parent's anchor. Synthesized parents already inhabit this
    /// append-only index, so following the parent chain always moves toward an
    /// earlier binding and terminates.
    pub fn diagnostic_span_for_binding(&self, binding: DeclBindingID) -> Option<Span> {
        let binding_data = self.binding(binding)?;
        match binding_data.origin() {
            DeclOrigin::Synthesized(origin) => origin
                .diagnostic_anchor()
                .or_else(|| self.diagnostic_span_for_binding(origin.parent())),
            DeclOrigin::Source(_) | DeclOrigin::Prelude(_) | DeclOrigin::Kernel => binding_data
                .name()
                .written_span()
                .or_else(|| self.declaration_span_for_binding(binding)),
        }
    }

    /// Returns an indexed specialization environment.
    pub fn substitution_environment(
        &self,
        id: SubstitutionEnvironmentID,
    ) -> Option<&SubstitutionEnvironment> {
        id.belongs_to(self.program)
            .then(|| self.substitution_environments.get(id.index()))
            .flatten()
    }

    /// Returns the number of canonical specialization environments allocated.
    ///
    /// The count includes the empty environment. It is primarily an observable
    /// interning invariant: repeated construction of the same frame does not
    /// increase this value.
    pub fn substitution_environment_count(&self) -> usize {
        self.substitution_environments.len()
    }

    /// Selects already-resolved declaration content under one environment.
    ///
    /// This operation only validates and records the two semantic identities.
    /// In particular, it does not interpret [`DeclContent::outer_content`] as a
    /// namespace relationship and does not search for members or wrapped
    /// content. Callers must first resolve the exact content layer they intend
    /// to select.
    pub fn select_content_under_substitutions(
        &self,
        content: DeclContentID,
        substitutions: SubstitutionEnvironmentID,
    ) -> Result<DeclRef, DeclarationSelectionError> {
        if self.content(content).is_none() {
            return Err(DeclarationSelectionError::UnknownContent { content });
        }
        if self.substitution_environment(substitutions).is_none() {
            return Err(DeclarationSelectionError::UnknownSubstitutionEnvironment {
                environment: substitutions,
            });
        }

        Ok(DeclRef::new(content, substitutions))
    }

    /// Returns the canonical environment containing no generic substitutions.
    ///
    /// Compile-time normalization starts from this environment before later
    /// specialization work appends program-owned argument frames. Keeping the
    /// identity on the declaration index ensures that even an empty environment
    /// cannot be mistaken for one owned by another checked program.
    pub(crate) fn empty_substitutions(&self) -> SubstitutionEnvironmentID {
        self.empty_substitutions
    }

    /// Returns whether a complete declaration reference resolves in this index.
    ///
    /// Checking both halves matters: owner equality alone does not prove that a
    /// fabricated arena index exists, and a declaration reference is meaningful
    /// only when both its selected content and substitution environment resolve.
    pub(crate) fn contains_reference(&self, declaration: DeclRef) -> bool {
        self.content(declaration.content()).is_some()
            && self
                .substitution_environment(declaration.substitutions())
                .is_some()
    }

    /// Returns the canonical argument bound to an exact generic parameter.
    ///
    /// `parameter` identifies both the parameter content and the environment in
    /// which its owning generic was selected. The search walks outward from
    /// `active_environment` and matches that exact owner reference before using
    /// the parameter's ordinal. Source names never participate. This makes an
    /// outer parameter available beneath nested specializations without
    /// allowing a same-named inner binder to capture it.
    pub(crate) fn substitution_for_generic_parameter(
        &self,
        active_environment: SubstitutionEnvironmentID,
        parameter: DeclRef,
    ) -> Result<Option<&CompileTimeNormalForm>, SubstitutionEnvironmentError> {
        if !self.contains_reference(parameter) {
            return Err(SubstitutionEnvironmentError::UnknownParameterReference { parameter });
        }

        let parameter_content = self
            .content(parameter.content())
            .expect("contains_reference validated the parameter content");
        let DeclContentKind::GenericParameter(parameter_kind) = parameter_content.kind() else {
            return Err(
                SubstitutionEnvironmentError::ExpectedGenericParameterContent { parameter },
            );
        };
        let exact_generic =
            DeclRef::new(parameter_kind.generic_content(), parameter.substitutions());

        let mut current = active_environment;
        loop {
            let environment = self.substitution_environment(current).ok_or(
                SubstitutionEnvironmentError::UnknownEnvironment {
                    environment: current,
                },
            )?;

            match environment {
                SubstitutionEnvironment::Empty => return Ok(None),
                SubstitutionEnvironment::Frame {
                    parent,
                    generic,
                    arguments,
                } => {
                    // Every frame passes these checks before it reaches either
                    // arena or interning map. Keep assertions near the lookup
                    // that relies on them so representation drift fails loudly.
                    debug_assert_eq!(generic.substitutions(), *parent);
                    debug_assert!(matches!(
                        self.content(generic.content()).map(DeclContent::kind),
                        Some(DeclContentKind::Generic(_))
                    ));

                    if *generic == exact_generic {
                        return Ok(Some(arguments.get(parameter_kind.ordinal()).expect(
                            "an interned frame has one argument per generic parameter",
                        )));
                    }
                    current = *parent;
                }
            }
        }
    }

    /// Interns one fully validated generic application as a persistent frame.
    ///
    /// The semantic specialization layer must normalize arguments and verify
    /// their parameter types before calling this final storage operation. This
    /// method enforces the declaration-side invariants: `generic` must select a
    /// generic content layer, its environment is the new frame's parent, and
    /// the argument list must have exactly the binder's arity.
    ///
    /// Validation and the canonical-map lookup precede every mutation. A
    /// rejected request therefore cannot leave either storage structure partly
    /// updated, while an equivalent request returns the existing identity.
    pub(crate) fn intern_substitution_environment(
        &mut self,
        generic: DeclRef,
        arguments: Box<[CompileTimeNormalForm]>,
    ) -> Result<SubstitutionEnvironmentID, SubstitutionEnvironmentError> {
        if !self.contains_reference(generic) {
            return Err(SubstitutionEnvironmentError::UnknownGenericReference { generic });
        }

        let generic_content = self
            .content(generic.content())
            .expect("contains_reference validated the generic content");
        let DeclContentKind::Generic(generic_kind) = generic_content.kind() else {
            return Err(SubstitutionEnvironmentError::ExpectedGenericContent { generic });
        };
        let expected = generic_kind.parameters().len();
        let actual = arguments.len();
        if actual != expected {
            return Err(SubstitutionEnvironmentError::WrongArgumentCount {
                generic,
                expected,
                actual,
            });
        }

        let environment = SubstitutionEnvironment::Frame {
            parent: generic.substitutions(),
            generic,
            arguments,
        };
        if let Some(existing) = self.substitution_environment_ids.get(&environment) {
            return Ok(*existing);
        }

        // All fallible validation is complete. The append occurs first so an
        // ID in the map always names an initialized arena element; insertion
        // cannot fail and the absence of a prior key was checked above.
        let id = SubstitutionEnvironmentID::new(self.program, self.substitution_environments.len());
        self.substitution_environments.push(environment.clone());
        let previous = self.substitution_environment_ids.insert(environment, id);
        debug_assert!(
            previous.is_none(),
            "the canonical-map lookup found no frame"
        );

        Ok(id)
    }

    /// Looks up one name from a lexical scope.
    ///
    /// Lookup stops at the nearest scope containing the name.  Scope distance
    /// therefore controls visibility, not overload ranking.  All declarations
    /// in the selected bucket remain explicit candidates.
    pub fn lookup(&self, starting_scope: ScopeID, name: &str) -> NameLookup {
        let mut scope_id = Some(starting_scope);

        while let Some(current_scope_id) = scope_id {
            let Some(scope) = self.scope(current_scope_id) else {
                return NameLookup::NotFound;
            };

            if let Some(bindings) = scope.names.get(name) {
                let candidates = bindings
                    .iter()
                    .map(|binding_id| LookupCandidate {
                        declaration: self.reference_to_binding(*binding_id),
                        contributing_scope: current_scope_id,
                    })
                    .collect::<Vec<_>>();

                return match candidates.as_slice() {
                    [] => NameLookup::NotFound,
                    [candidate] => NameLookup::Unique(*candidate),
                    _ => NameLookup::Overloaded(OverloadSet { candidates }),
                };
            }

            scope_id = scope.parent;
        }

        NameLookup::NotFound
    }

    pub(crate) fn index_function(
        &mut self,
        code_block_index: usize,
        function: &FunctionDeclarationSyntax,
    ) -> IndexedFunctionDeclaration {
        self.index_function_at_site(SyntaxDeclarationSite::Source { code_block_index }, function)
    }

    fn index_function_at_site(
        &mut self,
        site: SyntaxDeclarationSite,
        function: &FunctionDeclarationSyntax,
    ) -> IndexedFunctionDeclaration {
        let code_block_index = site.code_block_index();
        let declaration_scope = site.declaration_scope(self);
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index,
                span: function.span(),
            },
            kind: IndexedSyntaxKind::FunctionDeclaration,
        });

        let function_binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let origin = site.origin(syntax_id);

        // Every identity is selected before any table is extended, so all
        // ownership edges can be installed in their final form. Generic
        // content retains its established layout: outer generic content,
        // generic-parameter content, then inner function content. Runtime
        // parameter content follows the function because those parameters are
        // separate declarations owned by the concrete callable layer.
        let generic_parameter_syntax = function
            .generic_parameters()
            .map(|parameters| parameters.parameters())
            .unwrap_or_default();
        let runtime_parameter_syntax = function.parameters().parameters();
        let generic_layer_count = usize::from(function.generic_parameters().is_some());
        let generic_parameter_count = generic_parameter_syntax.len();
        let runtime_parameter_count = runtime_parameter_syntax.len();
        let generic_binding_start = self.bindings.len() + 1;
        let runtime_binding_start = generic_binding_start + generic_parameter_count;
        let generic_parameter_bindings = (0..generic_parameter_count)
            .map(|ordinal| DeclBindingID::new(self.program, generic_binding_start + ordinal))
            .collect::<Vec<_>>();
        let runtime_parameter_bindings = (0..runtime_parameter_count)
            .map(|ordinal| DeclBindingID::new(self.program, runtime_binding_start + ordinal))
            .collect::<Vec<_>>();
        let generic_content_id = function
            .generic_parameters()
            .map(|_| DeclContentID::new(self.program, self.contents.len()));
        let generic_parameter_content_start = self.contents.len() + generic_layer_count;
        let generic_parameter_contents = (0..generic_parameter_count)
            .map(|ordinal| {
                DeclContentID::new(self.program, generic_parameter_content_start + ordinal)
            })
            .collect::<Vec<_>>();
        let function_content_id = DeclContentID::new(
            self.program,
            generic_parameter_content_start + generic_parameter_count,
        );
        let runtime_parameter_content_start = function_content_id.index() + 1;
        let runtime_parameter_contents = (0..runtime_parameter_count)
            .map(|ordinal| {
                DeclContentID::new(self.program, runtime_parameter_content_start + ordinal)
            })
            .collect::<Vec<_>>();

        // Generic parameters become visible one at a time. Each annotation
        // therefore retains the prefix scope before its own binding, while the
        // signature scope after the loop contains the complete telescope.
        let mut annotation_scope = declaration_scope;
        let mut indexed_generic_parameter_bindings = Vec::with_capacity(generic_parameter_count);
        let mut indexed_generic_parameter_contents = Vec::with_capacity(generic_parameter_count);

        for (ordinal, parameter) in generic_parameter_syntax.iter().enumerate() {
            let parameter_syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
            let parameter_origin = site.origin(parameter_syntax_id);
            let parameter_binding_id = generic_parameter_bindings[ordinal];
            let parameter_content_id = generic_parameter_contents[ordinal];
            let visible_scope = self.allocate_scope(Some(annotation_scope));

            self.syntaxes.push(IndexedSyntax {
                origin: SourceSyntaxOrigin {
                    code_block_index,
                    span: parameter.span(),
                },
                kind: IndexedSyntaxKind::GenericParameter,
            });
            indexed_generic_parameter_bindings.push(DeclBinding {
                origin: parameter_origin,
                name: DeclName::named(parameter.name().text(), Some(parameter.name().span())),
                containing_scope: visible_scope,
                outermost_content: parameter_content_id,
            });
            indexed_generic_parameter_contents.push(DeclContent {
                binding: parameter_binding_id,
                outer_content: None,
                kind: DeclContentKind::GenericParameter(GenericParameterDeclContent {
                    generic_content: generic_content_id
                        .expect("generic parameters require outer generic content"),
                    ordinal,
                    annotation_scope,
                }),
            });
            annotation_scope = visible_scope;
        }

        let signature_scope = annotation_scope;

        // Runtime parameters all become visible at body entry, so one scope
        // contains the complete set. Its parent preserves access to the final
        // generic telescope without making runtime parameters visible in one
        // another's signature annotations.
        let body_scope = self.allocate_scope(Some(signature_scope));
        let mut indexed_runtime_parameter_bindings = Vec::with_capacity(runtime_parameter_count);
        let mut indexed_runtime_parameter_contents = Vec::with_capacity(runtime_parameter_count);

        for (ordinal, parameter) in runtime_parameter_syntax.iter().enumerate() {
            let parameter_syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
            let parameter_origin = site.origin(parameter_syntax_id);
            let parameter_binding_id = runtime_parameter_bindings[ordinal];
            let parameter_content_id = runtime_parameter_contents[ordinal];

            self.syntaxes.push(IndexedSyntax {
                origin: SourceSyntaxOrigin {
                    code_block_index,
                    span: parameter.span(),
                },
                kind: IndexedSyntaxKind::FunctionParameter,
            });
            indexed_runtime_parameter_bindings.push(DeclBinding {
                origin: parameter_origin,
                name: DeclName::named(parameter.name().text(), Some(parameter.name().span())),
                containing_scope: body_scope,
                outermost_content: parameter_content_id,
            });
            indexed_runtime_parameter_contents.push(DeclContent {
                binding: parameter_binding_id,
                outer_content: None,
                kind: DeclContentKind::FunctionParameter(FunctionParameterDeclContent {
                    function_content: function_content_id,
                    ordinal,
                }),
            });
        }

        let exposed_content = generic_content_id.unwrap_or(function_content_id);

        self.bindings.push(DeclBinding {
            origin,
            name: DeclName::named(function.name().text(), Some(function.name().span())),
            containing_scope: declaration_scope,
            outermost_content: exposed_content,
        });
        self.bindings.extend(indexed_generic_parameter_bindings);
        self.bindings.extend(indexed_runtime_parameter_bindings);

        if let Some(generic_content_id) = generic_content_id {
            self.contents.push(DeclContent {
                binding: function_binding_id,
                outer_content: None,
                kind: DeclContentKind::Generic(GenericDeclContent {
                    parameters: generic_parameter_bindings.clone(),
                    parameter_scope: signature_scope,
                    inner_content: function_content_id,
                }),
            });
            debug_assert_eq!(
                self.contents.len() - 1,
                generic_content_id.index(),
                "generic content should retain its preallocated identity"
            );
        }
        self.contents.extend(indexed_generic_parameter_contents);
        self.contents.push(DeclContent {
            binding: function_binding_id,
            outer_content: generic_content_id,
            kind: DeclContentKind::Function(FunctionDeclContent {
                parameters: runtime_parameter_bindings.clone(),
                body_scope,
            }),
        });
        self.contents.extend(indexed_runtime_parameter_contents);

        // Lookup never observes a binding whose selected content is absent.
        // All mutually-referential records enter their arenas before scope
        // insertion derives names and containing scopes from binding identity.
        self.insert_binding_into_scope(function_binding_id);
        for parameter in &generic_parameter_bindings {
            self.insert_binding_into_scope(*parameter);
        }
        for parameter in &runtime_parameter_bindings {
            self.insert_binding_into_scope(*parameter);
        }

        IndexedFunctionDeclaration {
            binding: function_binding_id,
            exposed_content,
            function_content: function_content_id,
            generic_content: generic_content_id,
            signature_scope,
        }
    }

    pub(crate) fn index_alias(
        &mut self,
        code_block_index: usize,
        alias: &AliasDeclarationSyntax,
    ) -> (SyntaxID, DeclBindingID, DeclContentID) {
        self.index_alias_at_site(SyntaxDeclarationSite::Source { code_block_index }, alias)
    }

    fn index_alias_at_site(
        &mut self,
        site: SyntaxDeclarationSite,
        alias: &AliasDeclarationSyntax,
    ) -> (SyntaxID, DeclBindingID, DeclContentID) {
        let code_block_index = site.code_block_index();
        let declaration_scope = site.declaration_scope(self);
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index,
                span: alias.span(),
            },
            kind: IndexedSyntaxKind::AliasDeclaration,
        });

        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        let origin = site.origin(syntax_id);

        self.bindings.push(DeclBinding {
            origin,
            name: DeclName::named(alias.name().text(), Some(alias.name().span())),
            containing_scope: declaration_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::Alias(AliasDeclContent),
        });
        self.insert_binding_into_scope(binding_id);

        (syntax_id, binding_id, content_id)
    }

    pub(crate) fn reference_to_content(&self, content: DeclContentID) -> DeclRef {
        DeclRef::new(content, self.empty_substitutions)
    }

    fn reference_to_binding(&self, binding: DeclBindingID) -> DeclRef {
        let content = self.bindings[binding.index()].outermost_content;
        self.reference_to_content(content)
    }

    fn allocate_scope(&mut self, parent: Option<ScopeID>) -> ScopeID {
        let id = ScopeID::new(self.program, self.scopes.len());
        self.scopes.push(Scope {
            parent,
            names: HashMap::new(),
        });
        id
    }

    fn allocate_kernel_type(&mut self, name: &str, checked_type: CheckedTypeTerm) {
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());

        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Kernel,
            name: DeclName::named(name, None),
            containing_scope: self.kernel_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::BuiltinType(BuiltinTypeDeclContent { checked_type }),
        });
        self.insert_binding_into_scope(binding_id);
    }

    #[allow(
        dead_code,
        reason = "the interface telescope contract precedes interface semantic indexing"
    )]
    fn append_synthesized_generic_parameter(
        &mut self,
        generic_content: DeclContentID,
        parent: DeclBindingID,
        role: SynthesizedDeclRole,
        name: &str,
        anchor: Option<Span>,
    ) -> DeclBindingID {
        assert!(
            !name.is_empty(),
            "a named synthesized parameter requires a nonempty spelling"
        );
        let parent_binding = self
            .binding(parent)
            .expect("a synthesized declaration requires a same-program parent");
        let (ordinal, annotation_scope) = {
            let generic = self
                .content(generic_content)
                .expect("a synthesized generic parameter requires existing generic content");
            assert_eq!(
                generic.binding(),
                parent,
                "the generic content must belong to the synthesized parameter's parent"
            );
            assert_eq!(
                parent_binding.outermost_content(),
                generic_content,
                "the synthesized parameter parent must expose the generic content being extended"
            );
            let DeclContentKind::Generic(generic) = generic.kind() else {
                panic!("a synthesized generic parameter can extend only generic content");
            };

            (generic.parameters().len(), generic.parameter_scope())
        };

        let visible_scope = self.allocate_scope(Some(annotation_scope));
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Synthesized(SynthesizedDeclOrigin::new(parent, role, anchor)),
            name: DeclName::named(name, None),
            containing_scope: visible_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::GenericParameter(GenericParameterDeclContent {
                generic_content,
                ordinal,
                annotation_scope,
            }),
        });

        let DeclContentKind::Generic(generic) = &mut self.contents[generic_content.index()].kind
        else {
            unreachable!("generic content was validated before arena extension");
        };
        generic.parameters.push(binding_id);
        generic.parameter_scope = visible_scope;
        self.insert_binding_into_scope(binding_id);

        binding_id
    }

    fn insert_binding_into_scope(&mut self, binding: DeclBindingID) {
        let (scope, name) = {
            let binding = self
                .binding(binding)
                .expect("scope insertion requires an indexed same-program binding");
            let name = match binding.name() {
                DeclName::Anonymous => None,
                DeclName::Named(name) => {
                    assert!(
                        !name.text().is_empty(),
                        "a named binding requires a nonempty lookup spelling"
                    );
                    match binding.origin() {
                        DeclOrigin::Source(_) | DeclOrigin::Prelude(_) => assert!(
                            name.written_span().is_some(),
                            "a named source or prelude binding requires a written name span"
                        ),
                        DeclOrigin::Synthesized(_) | DeclOrigin::Kernel => assert!(
                            name.written_span().is_none(),
                            "a named synthesized or kernel binding cannot have a written name span"
                        ),
                    }

                    Some(name.text().to_owned())
                }
            };

            (binding.containing_scope(), name)
        };
        let Some(name) = name else {
            return;
        };
        let bucket = self.scopes[scope.index()].names.entry(name).or_default();
        assert!(
            !bucket.contains(&binding),
            "one binding should enter a lexical scope at most once"
        );
        bucket.push(binding);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_literate::TokenRange;
    use lace_source::{BytePosition, SourceManager};
    use lace_syntax::{DeclarationSyntax, ModuleSyntax};

    fn declaration_index() -> (TypeStore, DeclarationIndex) {
        let program = SemanticProgramID::fresh();
        let types = TypeStore::new(program);
        let declarations = DeclarationIndex::new(program, &types);

        (types, declarations)
    }

    #[test]
    fn generic_function_content_and_parameters_have_their_distinct_owners() {
        let (_, mut declarations) = declaration_index();
        let function_syntax = parse_function(
            "func identity<T: Type, N: Int, V: T>(value: V) -> T { return value }\n",
        );
        let indexed = declarations.index_function(7, &function_syntax);
        let binding_id = indexed.binding();
        let binding = declarations.binding(binding_id).unwrap();
        let generic_id = binding.outermost_content();
        let generic = declarations.content(generic_id).unwrap();
        let DeclContentKind::Generic(generic_kind) = generic.kind() else {
            panic!("the binding should denote its outer generic content");
        };
        let function_id = generic_kind.inner_content();
        let function_content = declarations.content(function_id).unwrap();

        assert_eq!(generic.binding(), binding_id);
        assert_eq!(function_content.binding(), binding_id);
        assert_eq!(function_content.outer_content(), Some(generic_id));
        assert!(matches!(binding.origin(), DeclOrigin::Source(_)));
        assert_eq!(indexed.exposed_content(), generic_id);
        assert_eq!(indexed.function_content(), function_id);
        assert_eq!(indexed.generic_content(), Some(generic_id));
        assert_eq!(indexed.signature_scope(), generic_kind.parameter_scope());
        assert!(matches!(
            function_content.kind(),
            DeclContentKind::Function(_)
        ));

        let parameter_syntax = generic_parameter_syntax(&function_syntax);
        assert_eq!(generic_kind.parameters().len(), parameter_syntax.len());

        for (ordinal, (parameter_binding_id, parameter_syntax)) in generic_kind
            .parameters()
            .iter()
            .copied()
            .zip(parameter_syntax)
            .enumerate()
        {
            let parameter_binding = declarations.binding(parameter_binding_id).unwrap();
            let parameter_content = declarations
                .content(parameter_binding.outermost_content())
                .unwrap();
            let DeclContentKind::GenericParameter(parameter_kind) = parameter_content.kind() else {
                panic!("a generic parameter binding should expose parameter content");
            };
            let DeclOrigin::Source(parameter_syntax_id) = parameter_binding.origin() else {
                panic!("a source generic parameter should have a syntax origin");
            };
            let indexed_syntax = declarations.syntax(parameter_syntax_id).unwrap();

            assert_ne!(parameter_binding_id, binding_id);
            assert_eq!(parameter_content.binding(), parameter_binding_id);
            assert_eq!(parameter_content.outer_content(), None);
            assert_eq!(parameter_kind.generic_content(), generic_id);
            assert_eq!(parameter_kind.ordinal(), ordinal);
            assert_eq!(indexed_syntax.kind(), IndexedSyntaxKind::GenericParameter);
            assert_eq!(indexed_syntax.origin().code_block_index(), 7);
            assert_eq!(indexed_syntax.origin().span(), parameter_syntax.span());
            assert_eq!(
                parameter_binding.name().written_span(),
                Some(parameter_syntax.name().span())
            );
        }
    }

    #[test]
    fn generic_parameter_scopes_form_frozen_telescope_prefixes() {
        let (_, mut declarations) = declaration_index();
        let function =
            parse_function("func project<T: Type, N: Int, V: T>(value: V) -> T { return value }\n");
        let indexed = declarations.index_function(0, &function);
        let generic_id = indexed.generic_content().unwrap();
        let generic = declarations.content(generic_id).unwrap();
        let DeclContentKind::Generic(generic_kind) = generic.kind() else {
            panic!("a generic source function should expose generic content");
        };
        let parameter_names = ["T", "N", "V"];
        let mut expected_annotation_scope = declarations.module_scope();

        for (ordinal, parameter_binding_id) in generic_kind.parameters().iter().copied().enumerate()
        {
            let parameter_binding = declarations.binding(parameter_binding_id).unwrap();
            let parameter_content = declarations
                .content(parameter_binding.outermost_content())
                .unwrap();
            let DeclContentKind::GenericParameter(parameter_kind) = parameter_content.kind() else {
                panic!("the telescope should contain only generic parameters");
            };

            assert_eq!(parameter_kind.annotation_scope(), expected_annotation_scope);
            assert_eq!(
                declarations
                    .scope(parameter_binding.containing_scope())
                    .unwrap()
                    .parent(),
                Some(expected_annotation_scope)
            );

            for earlier_name in &parameter_names[..ordinal] {
                assert!(matches!(
                    declarations.lookup(parameter_kind.annotation_scope(), earlier_name),
                    NameLookup::Unique(_)
                ));
            }
            for unavailable_name in &parameter_names[ordinal..] {
                assert_eq!(
                    declarations.lookup(parameter_kind.annotation_scope(), unavailable_name),
                    NameLookup::NotFound
                );
            }

            let NameLookup::Unique(candidate) = declarations.lookup(
                parameter_binding.containing_scope(),
                parameter_names[ordinal],
            ) else {
                panic!("a parameter should become visible in its own prefix scope");
            };
            assert_eq!(
                candidate.declaration().content(),
                parameter_binding.outermost_content()
            );

            expected_annotation_scope = parameter_binding.containing_scope();
        }

        assert_eq!(generic_kind.parameter_scope(), expected_annotation_scope);
        assert_eq!(indexed.signature_scope(), expected_annotation_scope);
    }

    #[test]
    fn runtime_parameters_have_exact_identity_and_one_function_owned_body_scope() {
        let (_, mut declarations) = declaration_index();
        let function =
            parse_function("func project<T: Type>(value: T, count: Int32) -> T { return value }\n");
        let indexed = declarations.index_function(11, &function);
        let function_content = declarations.content(indexed.function_content()).unwrap();
        let DeclContentKind::Function(function_kind) = function_content.kind() else {
            panic!("the inner callable should expose function content");
        };
        let body_scope = function_kind.body_scope();
        let runtime_parameter_syntax = function.parameters().parameters();

        assert_eq!(
            declarations.scope(body_scope).unwrap().parent(),
            Some(indexed.signature_scope())
        );
        assert_eq!(
            function_kind.parameters().len(),
            runtime_parameter_syntax.len()
        );
        assert!(matches!(
            declarations.lookup(body_scope, "T"),
            NameLookup::Unique(_)
        ));

        for (ordinal, (parameter_binding_id, parameter_syntax)) in function_kind
            .parameters()
            .iter()
            .copied()
            .zip(runtime_parameter_syntax)
            .enumerate()
        {
            let parameter_binding = declarations.binding(parameter_binding_id).unwrap();
            let parameter_content = declarations
                .content(parameter_binding.outermost_content())
                .unwrap();
            let DeclContentKind::FunctionParameter(parameter_kind) = parameter_content.kind()
            else {
                panic!("a runtime parameter should expose function-parameter content");
            };
            let DeclOrigin::Source(parameter_syntax_id) = parameter_binding.origin() else {
                panic!("a source runtime parameter should retain a syntax origin");
            };
            let indexed_syntax = declarations.syntax(parameter_syntax_id).unwrap();

            assert_eq!(parameter_binding.containing_scope(), body_scope);
            assert_eq!(
                parameter_binding.name().text(),
                Some(parameter_syntax.name().text())
            );
            assert_eq!(
                parameter_binding.name().written_span(),
                Some(parameter_syntax.name().span())
            );
            assert_eq!(
                declarations.declaration_span_for_binding(parameter_binding_id),
                Some(parameter_syntax.span())
            );
            assert_eq!(parameter_content.binding(), parameter_binding_id);
            assert_eq!(parameter_content.outer_content(), None);
            assert_eq!(
                parameter_kind.function_content(),
                indexed.function_content()
            );
            assert_eq!(parameter_kind.ordinal(), ordinal);
            assert_eq!(indexed_syntax.kind(), IndexedSyntaxKind::FunctionParameter);
            assert_eq!(indexed_syntax.origin().code_block_index(), 11);
            assert_eq!(indexed_syntax.origin().span(), parameter_syntax.span());

            let NameLookup::Unique(candidate) =
                declarations.lookup(body_scope, parameter_syntax.name().text())
            else {
                panic!("each distinct runtime parameter should resolve in the body scope");
            };
            assert_eq!(
                candidate.declaration().content(),
                parameter_binding.outermost_content()
            );
        }
    }

    #[test]
    fn duplicate_runtime_parameter_names_share_one_overload_bucket() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function(
            "func duplicate(value: Int32, value: Int32) -> Int32 { return value }\n",
        );
        let indexed = declarations.index_function(0, &function);
        let function_content = declarations.content(indexed.function_content()).unwrap();
        let DeclContentKind::Function(function_kind) = function_content.kind() else {
            panic!("the declaration should expose function content");
        };
        let NameLookup::Overloaded(parameters) =
            declarations.lookup(function_kind.body_scope(), "value")
        else {
            panic!("same-name runtime parameters should remain distinct candidates");
        };

        assert_eq!(parameters.candidates().len(), 2);
        assert_ne!(
            parameters.candidates()[0].declaration().content(),
            parameters.candidates()[1].declaration().content()
        );
    }

    #[test]
    fn nongeneric_functions_keep_their_direct_content_and_module_scope() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function("func value() -> Int32 { return 0 }\n");
        let indexed = declarations.index_function(0, &function);

        assert_eq!(indexed.exposed_content(), indexed.function_content());
        assert_eq!(indexed.generic_content(), None);
        assert_eq!(indexed.signature_scope(), declarations.module_scope());

        let binding = declarations.binding(indexed.binding()).unwrap();
        let content = declarations.content(indexed.function_content()).unwrap();

        assert_eq!(binding.outermost_content(), indexed.function_content());
        assert_eq!(content.binding(), indexed.binding());
        assert_eq!(content.outer_content(), None);
        let DeclContentKind::Function(function_kind) = content.kind() else {
            panic!("the declaration should expose function content");
        };
        assert!(function_kind.parameters().is_empty());
        assert_eq!(
            declarations
                .scope(function_kind.body_scope())
                .unwrap()
                .parent(),
            Some(declarations.module_scope())
        );
    }

    #[test]
    fn kernel_types_use_ordinary_binding_and_content_identity() {
        let (types, declarations) = declaration_index();
        let NameLookup::Unique(candidate) =
            declarations.lookup(declarations.module_scope(), "Int32")
        else {
            panic!("Int32 should be inherited from the compiler kernel");
        };
        let content = declarations
            .content(candidate.declaration().content())
            .unwrap();

        let binding = declarations
            .binding_for_content(candidate.declaration().content())
            .unwrap();
        assert_eq!(binding.origin(), DeclOrigin::Kernel);
        assert!(matches!(
            content.kind(),
            DeclContentKind::BuiltinType(kind) if kind.checked_type() == types.int32()
        ));
    }

    #[test]
    fn prelude_syntax_uses_prelude_provenance_and_is_visible_only_inward() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function("func prelude_identity<T>(value: T) -> T { return value }\n");
        let indexed = declarations.index_function_at_site(
            SyntaxDeclarationSite::Prelude {
                code_block_index: 17,
            },
            &function,
        );
        let binding = declarations.binding(indexed.binding()).unwrap();
        let DeclOrigin::Prelude(function_syntax_id) = binding.origin() else {
            panic!("a prelude function should retain prelude syntax provenance");
        };

        assert_eq!(binding.containing_scope(), declarations.prelude_scope());
        assert_eq!(binding.name().text(), Some("prelude_identity"));
        assert_eq!(binding.name().written_span(), Some(function.name().span()));
        assert_eq!(
            declarations
                .syntax(function_syntax_id)
                .unwrap()
                .origin()
                .code_block_index(),
            17
        );
        assert_eq!(
            declarations.lookup(declarations.kernel_scope(), "prelude_identity"),
            NameLookup::NotFound
        );
        assert!(matches!(
            declarations.lookup(declarations.prelude_scope(), "prelude_identity"),
            NameLookup::Unique(_)
        ));
        assert!(matches!(
            declarations.lookup(declarations.module_scope(), "prelude_identity"),
            NameLookup::Unique(_)
        ));

        let generic = declarations
            .content(indexed.generic_content().unwrap())
            .unwrap();
        let DeclContentKind::Generic(generic) = generic.kind() else {
            panic!("the prelude function should retain its generic wrapper");
        };
        let parameter = declarations.binding(generic.parameters()[0]).unwrap();
        assert!(matches!(parameter.origin(), DeclOrigin::Prelude(_)));
        let parameter_content = declarations.content(parameter.outermost_content()).unwrap();
        let DeclContentKind::GenericParameter(parameter_content) = parameter_content.kind() else {
            panic!("the prelude telescope should contain a generic parameter");
        };
        assert_eq!(
            parameter_content.annotation_scope(),
            declarations.prelude_scope()
        );
    }

    #[test]
    fn anonymous_bindings_keep_identity_without_entering_lexical_lookup() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function("func hidden() -> Int32 { return 0 }\n");
        let indexed = declarations.index_function(0, &function);
        let binding_id = indexed.binding();
        let module_scope = declarations.module_scope();

        declarations.scopes[module_scope.index()]
            .names
            .remove("hidden");
        declarations.bindings[binding_id.index()].name = DeclName::Anonymous;
        declarations.insert_binding_into_scope(binding_id);

        assert_eq!(
            declarations.lookup(module_scope, "hidden"),
            NameLookup::NotFound
        );
        let binding = declarations.binding(binding_id).unwrap();
        assert!(matches!(binding.name(), DeclName::Anonymous));
        assert_eq!(binding.outermost_content(), indexed.function_content());
        assert_eq!(
            declarations
                .content(indexed.function_content())
                .unwrap()
                .binding(),
            binding_id
        );
    }

    #[test]
    fn synthesized_this_extends_an_existing_generic_telescope() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function("func ProtocolProbe() -> Int32 { return 0 }\n");
        let anchor = function.name().span();
        let indexed = declarations.index_function(0, &function);
        let parent = indexed.binding();
        let generic_content = wrap_function_in_empty_generic(&mut declarations, indexed);
        let prior_scope = declarations.module_scope();

        let this_binding_id = declarations.append_synthesized_generic_parameter(
            generic_content,
            parent,
            SynthesizedDeclRole::InterfaceThisParameter,
            "This",
            Some(anchor),
        );

        let this_binding = declarations.binding(this_binding_id).unwrap();
        assert_eq!(this_binding.name().text(), Some("This"));
        assert_eq!(this_binding.name().written_span(), None);
        let DeclOrigin::Synthesized(synthesized) = this_binding.origin() else {
            panic!("the implicit `This` parameter should retain synthesized provenance");
        };
        assert_eq!(synthesized.parent(), parent);
        assert_eq!(
            synthesized.role(),
            SynthesizedDeclRole::InterfaceThisParameter
        );
        assert_eq!(synthesized.diagnostic_anchor(), Some(anchor));
        assert_eq!(
            declarations.declaration_span_for_binding(this_binding_id),
            None
        );
        assert_eq!(
            declarations.diagnostic_span_for_binding(this_binding_id),
            Some(anchor)
        );

        let this_content = declarations
            .content(this_binding.outermost_content())
            .unwrap();
        assert_eq!(this_content.binding(), this_binding_id);
        let DeclContentKind::GenericParameter(this_parameter) = this_content.kind() else {
            panic!("synthesized `This` should participate as a generic parameter");
        };
        assert_eq!(this_parameter.generic_content(), generic_content);
        assert_eq!(this_parameter.ordinal(), 0);
        assert_eq!(this_parameter.annotation_scope(), prior_scope);

        let generic = declarations.content(generic_content).unwrap();
        let DeclContentKind::Generic(generic) = generic.kind() else {
            panic!("the synthesized parameter should extend generic content");
        };
        assert_eq!(generic.parameters(), &[this_binding_id]);
        let visible_scope = generic.parameter_scope();
        assert_ne!(visible_scope, prior_scope);
        assert_eq!(this_binding.containing_scope(), visible_scope);
        assert_eq!(
            declarations.scope(visible_scope).unwrap().parent(),
            Some(prior_scope)
        );
        assert_eq!(
            declarations.lookup(prior_scope, "This"),
            NameLookup::NotFound
        );
        let NameLookup::Unique(candidate) = declarations.lookup(visible_scope, "This") else {
            panic!("the new telescope prefix should expose synthesized `This`");
        };
        assert_eq!(
            candidate.declaration().content(),
            this_binding.outermost_content()
        );
    }

    #[test]
    fn synthesized_binding_without_an_anchor_inherits_its_parent_anchor() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function("func ProtocolProbe() -> Int32 { return 0 }\n");
        let parent_anchor = function.name().span();
        let indexed = declarations.index_function(0, &function);
        let parent = indexed.binding();
        let generic_content = wrap_function_in_empty_generic(&mut declarations, indexed);

        let this_binding = declarations.append_synthesized_generic_parameter(
            generic_content,
            parent,
            SynthesizedDeclRole::InterfaceThisParameter,
            "This",
            None,
        );

        let DeclOrigin::Synthesized(origin) = declarations.binding(this_binding).unwrap().origin()
        else {
            panic!("the implicit `This` parameter should retain synthesized provenance");
        };
        assert_eq!(origin.diagnostic_anchor(), None);
        assert_eq!(
            declarations.diagnostic_span_for_binding(this_binding),
            Some(parent_anchor)
        );
    }

    #[test]
    fn malformed_synthesized_parameter_name_is_rejected_before_inventory_mutation() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function("func ProtocolProbe() -> Int32 { return 0 }\n");
        let indexed = declarations.index_function(0, &function);
        let parent = indexed.binding();
        let generic_content = wrap_function_in_empty_generic(&mut declarations, indexed);
        let scope_count = declarations.scopes.len();
        let binding_count = declarations.bindings.len();
        let content_count = declarations.contents.len();
        let (parameters, parameter_scope) = {
            let DeclContentKind::Generic(generic) =
                declarations.content(generic_content).unwrap().kind()
            else {
                panic!("the test fixture should expose empty generic content");
            };
            (generic.parameters().to_vec(), generic.parameter_scope())
        };

        let rejected = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            declarations.append_synthesized_generic_parameter(
                generic_content,
                parent,
                SynthesizedDeclRole::InterfaceThisParameter,
                "",
                None,
            );
        }));

        assert!(rejected.is_err());
        assert_eq!(declarations.scopes.len(), scope_count);
        assert_eq!(declarations.bindings.len(), binding_count);
        assert_eq!(declarations.contents.len(), content_count);
        let DeclContentKind::Generic(generic) =
            declarations.content(generic_content).unwrap().kind()
        else {
            panic!("rejection should preserve the generic content kind");
        };
        assert_eq!(generic.parameters(), parameters);
        assert_eq!(generic.parameter_scope(), parameter_scope);
    }

    #[test]
    fn substitution_frames_are_structurally_interned_after_atomic_validation() {
        let (types, mut declarations) = declaration_index();
        let function =
            parse_function("func pair<Left: Int32, Right: Int32>() -> Int32 { return 0 }\n");
        let indexed = declarations.index_function(0, &function);
        let generic = declarations.reference_to_content(indexed.generic_content().unwrap());
        let left = CompileTimeNormalForm::Concrete(types.int32_value(1));
        let right = CompileTimeNormalForm::Concrete(types.int32_value(2));

        assert_eq!(declarations.substitution_environment_count(), 1);
        assert!(declarations
            .substitution_environment(declarations.empty_substitutions())
            .unwrap()
            .is_empty());

        let error = declarations
            .intern_substitution_environment(generic, vec![left.clone()].into_boxed_slice())
            .unwrap_err();
        assert_eq!(
            error,
            SubstitutionEnvironmentError::WrongArgumentCount {
                generic,
                expected: 2,
                actual: 1,
            }
        );
        assert_eq!(
            declarations.substitution_environment_count(),
            1,
            "a rejected frame must not partially mutate either intern table"
        );

        let concrete_function = declarations.reference_to_content(indexed.function_content());
        let error = declarations
            .intern_substitution_environment(
                concrete_function,
                vec![left.clone(), right.clone()].into_boxed_slice(),
            )
            .unwrap_err();
        assert_eq!(
            error,
            SubstitutionEnvironmentError::ExpectedGenericContent {
                generic: concrete_function,
            }
        );
        assert_eq!(declarations.substitution_environment_count(), 1);

        let foreign_environment = SubstitutionEnvironmentID::new(SemanticProgramID::fresh(), 0);
        assert_eq!(
            declarations.select_content_under_substitutions(
                indexed.generic_content().unwrap(),
                foreign_environment,
            ),
            Err(DeclarationSelectionError::UnknownSubstitutionEnvironment {
                environment: foreign_environment,
            })
        );

        let arguments = vec![left, right].into_boxed_slice();
        let first = declarations
            .intern_substitution_environment(generic, arguments.clone())
            .unwrap();
        let repeated = declarations
            .intern_substitution_environment(generic, arguments.clone())
            .unwrap();

        assert_eq!(first, repeated);
        assert_eq!(declarations.substitution_environment_count(), 2);
        let frame = declarations.substitution_environment(first).unwrap();
        assert!(!frame.is_empty());
        assert_eq!(frame.parent(), Some(declarations.empty_substitutions()));
        assert_eq!(frame.generic(), Some(generic));
        assert_eq!(frame.arguments(), arguments.as_ref());
        assert_eq!(frame.argument_count(), 2);
    }

    #[test]
    fn nested_frames_substitute_parameters_by_exact_binder_and_ordinal() {
        let (types, mut declarations) = declaration_index();
        let outer = declarations.index_function(
            0,
            &parse_function("func outer<N: Int32>() -> Int32 { return 0 }\n"),
        );
        let inner = declarations.index_function(
            1,
            &parse_function("func inner<N: Int32>() -> Int32 { return 0 }\n"),
        );
        let outer_generic_id = outer.generic_content().unwrap();
        let inner_generic_id = inner.generic_content().unwrap();
        let outer_parameter_id = generic_parameter_content(&declarations, outer_generic_id, 0);
        let inner_parameter_id = generic_parameter_content(&declarations, inner_generic_id, 0);
        let outer_generic = declarations.reference_to_content(outer_generic_id);
        let outer_parameter = declarations.reference_to_content(outer_parameter_id);
        let outer_argument = CompileTimeNormalForm::Concrete(types.int32_value(4));
        let inner_argument = CompileTimeNormalForm::Concrete(types.int32_value(8));

        let outer_environment = declarations
            .intern_substitution_environment(
                outer_generic,
                vec![outer_argument.clone()].into_boxed_slice(),
            )
            .unwrap();
        let inner_generic = declarations
            .select_content_under_substitutions(inner_generic_id, outer_environment)
            .unwrap();
        let inner_parameter = declarations
            .select_content_under_substitutions(inner_parameter_id, outer_environment)
            .unwrap();
        let inner_environment = declarations
            .intern_substitution_environment(
                inner_generic,
                vec![inner_argument.clone()].into_boxed_slice(),
            )
            .unwrap();

        assert_eq!(
            declarations
                .substitution_for_generic_parameter(inner_environment, inner_parameter)
                .unwrap(),
            Some(&inner_argument)
        );
        assert_eq!(
            declarations
                .substitution_for_generic_parameter(inner_environment, outer_parameter)
                .unwrap(),
            Some(&outer_argument),
            "the parent chain must preserve substitutions for outer binders"
        );
        assert_eq!(
            declarations
                .substitution_for_generic_parameter(
                    inner_environment,
                    declarations.reference_to_content(inner_parameter_id),
                )
                .unwrap(),
            None,
            "the same content beneath a different environment is a different binder"
        );

        let selected_inner_content = declarations
            .select_content_under_substitutions(inner.function_content(), inner_environment)
            .unwrap();
        assert_eq!(selected_inner_content.substitutions(), inner_environment);
        assert_eq!(
            declarations
                .content(selected_inner_content.content())
                .unwrap()
                .outer_content(),
            Some(inner_generic_id),
            "selection must not reinterpret content wrapping as a namespace path"
        );
    }

    fn parse_function(text: &str) -> FunctionDeclarationSyntax {
        let module = parse_module(text);
        let [DeclarationSyntax::Function(function)] = module.declarations() else {
            panic!("test source should contain exactly one function");
        };

        function.as_ref().clone()
    }

    fn generic_parameter_syntax(
        function: &FunctionDeclarationSyntax,
    ) -> &[lace_syntax::GenericParameterSyntax] {
        function
            .generic_parameters()
            .expect("test function should be generic")
            .parameters()
    }

    fn generic_parameter_content(
        declarations: &DeclarationIndex,
        generic_id: DeclContentID,
        ordinal: usize,
    ) -> DeclContentID {
        let generic = declarations.content(generic_id).unwrap();
        let DeclContentKind::Generic(generic_kind) = generic.kind() else {
            panic!("test declaration should expose generic content");
        };
        let parameter_binding = declarations
            .binding(generic_kind.parameters()[ordinal])
            .unwrap();
        parameter_binding.outermost_content()
    }

    fn wrap_function_in_empty_generic(
        declarations: &mut DeclarationIndex,
        indexed: IndexedFunctionDeclaration,
    ) -> DeclContentID {
        let generic_content = DeclContentID::new(declarations.program, declarations.contents.len());
        declarations.bindings[indexed.binding().index()].outermost_content = generic_content;
        declarations.contents[indexed.function_content().index()].outer_content =
            Some(generic_content);
        declarations.contents.push(DeclContent {
            binding: indexed.binding(),
            outer_content: None,
            kind: DeclContentKind::Generic(GenericDeclContent {
                parameters: Vec::new(),
                parameter_scope: indexed.signature_scope(),
                inner_content: indexed.function_content(),
            }),
        });

        generic_content
    }

    fn parse_module(text: &str) -> ModuleSyntax {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("declarations-test.lace", text);
        let source = sources.source(source_id).expect("test source should exist");
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the whole test source should form a valid span");
        let lexed_code_block =
            lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
        let chunks = lace_literate::chunk_code_block(&lexed_code_block);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));

        lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk)
            .expect("test source should parse as a module")
    }
}
