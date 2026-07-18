//! Program-owned declaration identity, content, and lexical lookup.
//!
//! A declaration's spelling is a lookup key and useful diagnostic text, but it
//! is not the declaration.  This module inventories each declaration into two
//! related identities: a [`DeclBinding`] for the logical name introduced to a
//! scope, and one or more [`DeclContent`] layers for what that declaration
//! denotes.  The distinction lets a future generic declaration have one
//! programmer-visible binding whose generic content wraps function, record, or
//! protocol content.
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
    /// A generic binder layer wrapping another content layer.
    Generic(GenericDeclContent),
    /// A type supplied by the compiler's initial prelude.
    BuiltinType(BuiltinTypeDeclContent),
}

/// Concrete content for a transparent compile-time alias.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AliasDeclContent;

/// Concrete function content.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FunctionDeclContent;

/// A generic layer shared by every declaration form that can be generic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericDeclContent {
    parameters: Vec<DeclBindingID>,
    inner_content: DeclContentID,
}

impl GenericDeclContent {
    /// Returns typed compile-time parameter bindings in declaration order.
    pub fn parameters(&self) -> &[DeclBindingID] {
        &self.parameters
    }

    /// Returns the concrete content wrapped by this generic layer.
    pub fn inner_content(&self) -> DeclContentID {
        self.inner_content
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
    ) -> (SyntaxID, DeclBindingID, DeclContentID) {
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index,
                span: function.span(),
            },
            kind: IndexedSyntaxKind::FunctionDeclaration,
        });

        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        let origin = DeclOrigin::Syntax(syntax_id);

        self.bindings.push(DeclBinding {
            origin,
            name: function.name().text().to_owned(),
            name_span: Some(function.name().span()),
            declaration_span: Some(function.span()),
            containing_scope: self.module_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            origin,
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::Function(FunctionDeclContent),
        });
        self.insert_name(self.module_scope, function.name().text(), binding_id);

        (syntax_id, binding_id, content_id)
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

    #[cfg(test)]
    fn allocate_synthetic_generic_function(&mut self, name: &str) -> DeclBindingID {
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let generic_content_id = DeclContentID::new(self.program, self.contents.len());
        let function_content_id = DeclContentID::new(self.program, self.contents.len() + 1);

        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Builtin,
            name: name.to_owned(),
            name_span: None,
            declaration_span: None,
            containing_scope: self.module_scope,
            outermost_content: generic_content_id,
        });
        self.contents.push(DeclContent {
            origin: DeclOrigin::Builtin,
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::Generic(GenericDeclContent {
                parameters: Vec::new(),
                inner_content: function_content_id,
            }),
        });
        self.contents.push(DeclContent {
            origin: DeclOrigin::Builtin,
            binding: binding_id,
            outer_content: Some(generic_content_id),
            kind: DeclContentKind::Function(FunctionDeclContent),
        });
        self.insert_name(self.module_scope, name, binding_id);

        binding_id
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn declaration_index() -> (TypeStore, DeclarationIndex) {
        let program = SemanticProgramID::fresh();
        let types = TypeStore::new(program);
        let declarations = DeclarationIndex::new(program, &types);

        (types, declarations)
    }

    #[test]
    fn generic_and_function_content_share_one_logical_binding() {
        let (_, mut declarations) = declaration_index();
        let binding_id = declarations.allocate_synthetic_generic_function("identity");
        let binding = declarations.binding(binding_id).unwrap();
        let generic_id = binding.outermost_content();
        let generic = declarations.content(generic_id).unwrap();
        let DeclContentKind::Generic(generic_kind) = generic.kind() else {
            panic!("the binding should denote its outer generic content");
        };
        let function_id = generic_kind.inner_content();
        let function = declarations.content(function_id).unwrap();

        assert_eq!(generic.binding(), binding_id);
        assert_eq!(function.binding(), binding_id);
        assert_eq!(function.outer_content(), Some(generic_id));
        assert!(matches!(
            function.kind(),
            DeclContentKind::Function(FunctionDeclContent)
        ));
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
}
