//! Program-owned declaration identity, content, and lexical lookup.
//!
//! A declaration's spelling is a lookup key and useful diagnostic text, but it
//! is not the declaration.  This module inventories each declaration into two
//! related identities: a [`DeclBinding`] for the logical name introduced to a
//! scope, and one or more [`DeclContent`] layers for what that declaration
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

use lace_source::Span;
use lace_syntax::{AliasDeclarationSyntax, FunctionDeclarationSyntax};

use crate::{
    CheckedTypeTerm, DeclBindingID, DeclContentID, ScopeID, SemanticProgramID,
    SubstitutionEnvironmentID, SyntaxID, TypeStore,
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

/// Describes whether a declaration came from source syntax or the compiler.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeclOrigin {
    /// The declaration was introduced by an indexed source occurrence.
    Syntax(SyntaxID),
    /// The declaration is supplied by the compiler's initial prelude.
    Builtin,
}

/// The logical declaration that introduces one name into one scope.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclBinding {
    origin: DeclOrigin,
    name: String,
    name_span: Option<Span>,
    declaration_span: Option<Span>,
    containing_scope: ScopeID,
    outermost_content: DeclContentID,
}

impl DeclBinding {
    /// Returns where this declaration came from.
    pub fn origin(&self) -> DeclOrigin {
        self.origin
    }

    /// Returns the source spelling used to bind the declaration.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the name's source span, when the declaration came from source.
    pub fn name_span(&self) -> Option<Span> {
        self.name_span
    }

    /// Returns the full declaration span, when one exists.
    pub fn declaration_span(&self) -> Option<Span> {
        self.declaration_span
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
    origin: DeclOrigin,
    binding: DeclBindingID,
    outer_content: Option<DeclContentID>,
    kind: DeclContentKind,
}

impl DeclContent {
    /// Returns where this content layer came from.
    pub fn origin(&self) -> DeclOrigin {
        self.origin
    }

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
    /// A type supplied by the compiler's initial prelude.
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

/// One interned generic-substitution environment.
///
/// later implementation needs only the canonical empty environment.  The identity and
/// owner are established now so later implementation can add parent-linked argument layers
/// without changing every declaration reference in HIR.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SubstitutionEnvironment {
    parent: Option<SubstitutionEnvironmentID>,
}

impl SubstitutionEnvironment {
    /// Returns whether this environment supplies no specialization layers.
    pub fn is_empty(self) -> bool {
        self.parent.is_none()
    }

    /// Returns the less-specialized enclosing environment, when present.
    pub fn parent(self) -> Option<SubstitutionEnvironmentID> {
        self.parent
    }
}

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
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclarationIndex {
    program: SemanticProgramID,
    syntaxes: Vec<IndexedSyntax>,
    scopes: Vec<Scope>,
    bindings: Vec<DeclBinding>,
    contents: Vec<DeclContent>,
    substitution_environments: Vec<SubstitutionEnvironment>,
    prelude_scope: ScopeID,
    module_scope: ScopeID,
    empty_substitutions: SubstitutionEnvironmentID,
}

impl DeclarationIndex {
    pub(crate) fn new(program: SemanticProgramID, types: &TypeStore) -> Self {
        let mut index = Self {
            program,
            syntaxes: Vec::new(),
            scopes: Vec::new(),
            bindings: Vec::new(),
            contents: Vec::new(),
            substitution_environments: vec![SubstitutionEnvironment { parent: None }],
            prelude_scope: ScopeID::new(program, 0),
            module_scope: ScopeID::new(program, 0),
            empty_substitutions: SubstitutionEnvironmentID::new(program, 0),
        };

        let prelude_scope = index.allocate_scope(None);
        let module_scope = index.allocate_scope(Some(prelude_scope));
        index.prelude_scope = prelude_scope;
        index.module_scope = module_scope;
        index.allocate_builtin_type("Type", types.type_classifier());
        index.allocate_builtin_type("Int", types.int());
        index.allocate_builtin_type("Int32", types.int32());

        index
    }

    /// Returns the compiler-prelude scope enclosing the module scope.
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

    /// Returns an indexed specialization environment.
    pub fn substitution_environment(
        &self,
        id: SubstitutionEnvironmentID,
    ) -> Option<&SubstitutionEnvironment> {
        id.belongs_to(self.program)
            .then(|| self.substitution_environments.get(id.index()))
            .flatten()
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
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index,
                span: function.span(),
            },
            kind: IndexedSyntaxKind::FunctionDeclaration,
        });

        let function_binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let origin = DeclOrigin::Syntax(syntax_id);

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
        let mut annotation_scope = self.module_scope;
        let mut indexed_generic_parameter_bindings = Vec::with_capacity(generic_parameter_count);
        let mut indexed_generic_parameter_contents = Vec::with_capacity(generic_parameter_count);

        for (ordinal, parameter) in generic_parameter_syntax.iter().enumerate() {
            let parameter_syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
            let parameter_origin = DeclOrigin::Syntax(parameter_syntax_id);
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
                name: parameter.name().text().to_owned(),
                name_span: Some(parameter.name().span()),
                declaration_span: Some(parameter.span()),
                containing_scope: visible_scope,
                outermost_content: parameter_content_id,
            });
            indexed_generic_parameter_contents.push(DeclContent {
                origin: parameter_origin,
                binding: parameter_binding_id,
                outer_content: None,
                kind: DeclContentKind::GenericParameter(GenericParameterDeclContent {
                    generic_content: generic_content_id
                        .expect("generic parameters require outer generic content"),
                    ordinal,
                    annotation_scope,
                }),
            });
            self.insert_name(visible_scope, parameter.name().text(), parameter_binding_id);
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
            let parameter_origin = DeclOrigin::Syntax(parameter_syntax_id);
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
                name: parameter.name().text().to_owned(),
                name_span: Some(parameter.name().span()),
                declaration_span: Some(parameter.span()),
                containing_scope: body_scope,
                outermost_content: parameter_content_id,
            });
            indexed_runtime_parameter_contents.push(DeclContent {
                origin: parameter_origin,
                binding: parameter_binding_id,
                outer_content: None,
                kind: DeclContentKind::FunctionParameter(FunctionParameterDeclContent {
                    function_content: function_content_id,
                    ordinal,
                }),
            });
            self.insert_name(body_scope, parameter.name().text(), parameter_binding_id);
        }

        let exposed_content = generic_content_id.unwrap_or(function_content_id);

        self.bindings.push(DeclBinding {
            origin,
            name: function.name().text().to_owned(),
            name_span: Some(function.name().span()),
            declaration_span: Some(function.span()),
            containing_scope: self.module_scope,
            outermost_content: exposed_content,
        });
        self.bindings.extend(indexed_generic_parameter_bindings);
        self.bindings.extend(indexed_runtime_parameter_bindings);

        if let Some(generic_content_id) = generic_content_id {
            self.contents.push(DeclContent {
                origin,
                binding: function_binding_id,
                outer_content: None,
                kind: DeclContentKind::Generic(GenericDeclContent {
                    parameters: generic_parameter_bindings,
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
            origin,
            binding: function_binding_id,
            outer_content: generic_content_id,
            kind: DeclContentKind::Function(FunctionDeclContent {
                parameters: runtime_parameter_bindings,
                body_scope,
            }),
        });
        self.contents.extend(indexed_runtime_parameter_contents);
        self.insert_name(
            self.module_scope,
            function.name().text(),
            function_binding_id,
        );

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
        let origin = DeclOrigin::Syntax(syntax_id);

        self.bindings.push(DeclBinding {
            origin,
            name: alias.name().text().to_owned(),
            name_span: Some(alias.name().span()),
            declaration_span: Some(alias.span()),
            containing_scope: self.module_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            origin,
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::Alias(AliasDeclContent),
        });
        self.insert_name(self.module_scope, alias.name().text(), binding_id);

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

    fn allocate_builtin_type(&mut self, name: &str, checked_type: CheckedTypeTerm) {
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());

        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Builtin,
            name: name.to_owned(),
            name_span: None,
            declaration_span: None,
            containing_scope: self.prelude_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            origin: DeclOrigin::Builtin,
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::BuiltinType(BuiltinTypeDeclContent { checked_type }),
        });
        self.insert_name(self.prelude_scope, name, binding_id);
    }

    fn insert_name(&mut self, scope: ScopeID, name: &str, binding: DeclBindingID) {
        self.scopes[scope.index()]
            .names
            .entry(name.to_owned())
            .or_default()
            .push(binding);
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
        assert!(matches!(binding.origin(), DeclOrigin::Syntax(_)));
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
            let DeclOrigin::Syntax(parameter_syntax_id) = parameter_binding.origin() else {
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
                parameter_binding.name_span(),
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
            let DeclOrigin::Syntax(parameter_syntax_id) = parameter_content.origin() else {
                panic!("a source runtime parameter should retain a syntax origin");
            };
            let indexed_syntax = declarations.syntax(parameter_syntax_id).unwrap();

            assert_eq!(parameter_binding.containing_scope(), body_scope);
            assert_eq!(parameter_binding.name(), parameter_syntax.name().text());
            assert_eq!(
                parameter_binding.name_span(),
                Some(parameter_syntax.name().span())
            );
            assert_eq!(
                parameter_binding.declaration_span(),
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
    fn builtin_types_use_ordinary_binding_and_content_identity() {
        let (types, declarations) = declaration_index();
        let NameLookup::Unique(candidate) =
            declarations.lookup(declarations.module_scope(), "Int32")
        else {
            panic!("Int32 should be inherited from the compiler prelude");
        };
        let content = declarations
            .content(candidate.declaration().content())
            .unwrap();

        assert_eq!(content.origin(), DeclOrigin::Builtin);
        assert!(matches!(
            content.kind(),
            DeclContentKind::BuiltinType(kind) if kind.checked_type() == types.int32()
        ));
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
