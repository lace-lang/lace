//! Program-owned operator declarations and precedence meaning.
//!
//! Operator metadata is deliberately separate from [`crate::DeclarationIndex`].
//! Ordinary functions participate in lexical lookup and overload resolution,
//! but an operator declaration and its precedence group are non-overloadable
//! facts supplied by a provider closure. Keeping those identity spaces
//! separate prevents lexical shadowing or source order from choosing metadata.
//!
//! Checking builds syntax-backed shells eagerly, after every provider is known,
//! and seals them before any function body is checked. Only the immutable
//! [`OperatorMetadataStore`] below reaches a successful [`crate::CheckedProgram`].

mod checking;
mod precedence_graph;

use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fmt;

use lace_source::Span;
use lace_syntax::OperatorFixity;

use crate::{
    DeclContentID, DeclRef, ModuleID, OperatorDeclarationID, OperatorMetadataClosureID,
    OperatorMetadataProviderID, PrecedenceGroupID, SemanticProgramID,
};

pub(crate) use checking::{OperatorCallableSource, OperatorMetadataIndexer};

/// Exact declaration key of one symbolic operator.
///
/// Spelling comparison is byte-for-byte. The compiler does not normalize
/// Unicode or infer fixity from a familiar symbol when resolving metadata.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct OperatorKey {
    fixity: OperatorFixity,
    spelling: String,
}

impl OperatorKey {
    /// Creates an exact fixity-and-spelling key.
    pub fn new(fixity: OperatorFixity, spelling: impl Into<String>) -> Self {
        Self {
            fixity,
            spelling: spelling.into(),
        }
    }

    /// Returns the declared operator fixity.
    pub fn fixity(&self) -> OperatorFixity {
        self.fixity
    }

    /// Returns the exact symbolic spelling.
    pub fn spelling(&self) -> &str {
        &self.spelling
    }
}

/// Semantic associativity of one precedence group.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PrecedenceAssociativity {
    /// Repeated operators group from the left.
    Left,
    /// Repeated operators group from the right.
    Right,
    /// Repeated operators require explicit grouping.
    None,
}

/// Complete partial-order comparison between two precedence groups.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PrecedenceComparison {
    /// Both handles identify the same group.
    Equal,
    /// The left group binds more tightly than the right group.
    Higher,
    /// The left group binds less tightly than the right group.
    Lower,
    /// The declared graph supplies no ordering in either direction.
    Incomparable,
}

/// Source domain represented by one metadata provider.
///
/// Each provider belongs to one logical module. Sealing builds a base closure
/// from that module's providers plus inherited prelude providers; sibling
/// modules never become visible merely because they share a checked program.
/// Explicit provider records leave a seam for later import/re-export closures.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OperatorMetadataProviderSource {
    /// The compiler-supplied Lace prelude module.
    EmbeddedPrelude {
        /// Logical module that owns this provider.
        module: ModuleID,
        /// Document-local code-block index used by source diagnostics.
        code_block_index: usize,
        /// Span of the complete parsed prelude module.
        span: Span,
    },
    /// One environment or primary-source module chunk in the semantic input.
    ModuleChunk {
        /// Logical module that owns this provider.
        module: ModuleID,
        /// Document-local code-block index used by source diagnostics.
        code_block_index: usize,
        /// Span of the complete parsed module chunk.
        span: Span,
    },
}

impl OperatorMetadataProviderSource {
    /// Returns the logical module that owns this metadata provider.
    pub fn module(self) -> ModuleID {
        match self {
            Self::EmbeddedPrelude { module, .. } | Self::ModuleChunk { module, .. } => module,
        }
    }
}

/// One provider participating in operator-metadata visibility.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperatorMetadataProvider {
    id: OperatorMetadataProviderID,
    source: OperatorMetadataProviderSource,
}

impl OperatorMetadataProvider {
    /// Returns the provider's program-owned identity.
    pub fn id(&self) -> OperatorMetadataProviderID {
        self.id
    }

    /// Returns the source domain represented by this provider.
    pub fn source(&self) -> OperatorMetadataProviderSource {
        self.source
    }
}

/// One explicit set of transitively visible metadata providers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperatorMetadataClosure {
    id: OperatorMetadataClosureID,
    providers: Box<[OperatorMetadataProviderID]>,
}

impl OperatorMetadataClosure {
    /// Returns the closure's program-owned identity.
    pub fn id(&self) -> OperatorMetadataClosureID {
        self.id
    }

    /// Returns provider identities in deterministic presentation order.
    ///
    /// This order is diagnostic data only. It never resolves a duplicate or
    /// supplies an unstated precedence relationship.
    pub fn providers(&self) -> &[OperatorMetadataProviderID] {
        &self.providers
    }
}

/// Sealed meaning of one precedence-group declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrecedenceGroup {
    id: PrecedenceGroupID,
    name: String,
    associativity: PrecedenceAssociativity,
    declaration_span: Span,
}

impl PrecedenceGroup {
    /// Returns the group's program-owned identity.
    pub fn id(&self) -> PrecedenceGroupID {
        self.id
    }

    /// Returns the exact declared name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the declared associativity, with omission normalized to `none`.
    pub fn associativity(&self) -> PrecedenceAssociativity {
        self.associativity
    }

    /// Returns the complete source declaration span.
    pub fn declaration_span(&self) -> Span {
        self.declaration_span
    }
}

/// Sealed meaning of one operator declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperatorDeclaration {
    id: OperatorDeclarationID,
    key: OperatorKey,
    precedence_group: Option<PrecedenceGroupID>,
    declaration_span: Span,
}

impl OperatorDeclaration {
    /// Returns the declaration's program-owned identity.
    pub fn id(&self) -> OperatorDeclarationID {
        self.id
    }

    /// Returns the exact fixity-and-spelling key.
    pub fn key(&self) -> &OperatorKey {
        &self.key
    }

    /// Returns the exact precedence group of an infix declaration.
    ///
    /// Prefix and postfix identities do not participate in expression
    /// association and consequently return `None`.
    pub fn precedence_group(&self) -> Option<PrecedenceGroupID> {
        self.precedence_group
    }

    /// Returns the complete source declaration span.
    pub fn declaration_span(&self) -> Span {
        self.declaration_span
    }
}

/// Source role of an ordinary callable attached to operator metadata.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OperatorCallableRole {
    /// A function declared outside an implementation body.
    Function,
    /// A function declared directly in an implementation body.
    ImplementationMember,
    /// A bodyless callable requirement declared by an interface.
    InterfaceRequirement,
}

/// Exact ordinary callable identity attached to one operator declaration.
///
/// Generic callables retain both their exposed generic shell and their wrapped
/// function or requirement content. Non-generic callables use the same
/// declaration reference for both fields.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperatorCallable {
    operator: OperatorDeclarationID,
    exposed_declaration: DeclRef,
    callable_declaration: DeclRef,
    role: OperatorCallableRole,
    declaration_span: Span,
    providers: Box<[OperatorMetadataProviderID]>,
}

impl OperatorCallable {
    /// Returns the exact operator metadata implemented or required.
    pub fn operator(&self) -> OperatorDeclarationID {
        self.operator
    }

    /// Returns the declaration identity selected by ordinary name lookup.
    pub fn exposed_declaration(&self) -> DeclRef {
        self.exposed_declaration
    }

    /// Returns the wrapped concrete function or requirement content.
    pub fn callable_declaration(&self) -> DeclRef {
        self.callable_declaration
    }

    /// Returns the callable's source role.
    pub fn role(&self) -> OperatorCallableRole {
        self.role
    }

    /// Returns the complete definition or requirement span.
    pub fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// Returns providers through which this callable occurrence was exposed.
    pub fn providers(&self) -> &[OperatorMetadataProviderID] {
        &self.providers
    }
}

/// Failed lookup of a program-owned operator-metadata identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OperatorMetadataLookupError {
    /// A provider identity belongs to another checked program.
    ForeignProvider(OperatorMetadataProviderID),
    /// A same-program provider identity has no record in this store.
    UnknownProvider(OperatorMetadataProviderID),
    /// A closure identity belongs to another checked program.
    ForeignClosure(OperatorMetadataClosureID),
    /// A same-program closure identity has no record in this store.
    UnknownClosure(OperatorMetadataClosureID),
    /// A precedence-group identity belongs to another checked program.
    ForeignPrecedenceGroup(PrecedenceGroupID),
    /// A same-program precedence-group identity has no record in this store.
    UnknownPrecedenceGroup(PrecedenceGroupID),
    /// An operator identity belongs to another checked program.
    ForeignOperator(OperatorDeclarationID),
    /// A same-program operator identity has no record in this store.
    UnknownOperator(OperatorDeclarationID),
    /// A callable reference belongs to another checked program.
    ForeignCallable(DeclRef),
}

impl fmt::Display for OperatorMetadataLookupError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignProvider(provider) => {
                write!(
                    formatter,
                    "metadata provider {provider:?} belongs to another program"
                )
            }
            Self::UnknownProvider(provider) => {
                write!(
                    formatter,
                    "metadata provider {provider:?} is not in this store"
                )
            }
            Self::ForeignClosure(closure) => {
                write!(
                    formatter,
                    "metadata closure {closure:?} belongs to another program"
                )
            }
            Self::UnknownClosure(closure) => {
                write!(
                    formatter,
                    "metadata closure {closure:?} is not in this store"
                )
            }
            Self::ForeignPrecedenceGroup(group) => {
                write!(
                    formatter,
                    "precedence group {group:?} belongs to another program"
                )
            }
            Self::UnknownPrecedenceGroup(group) => {
                write!(formatter, "precedence group {group:?} is not in this store")
            }
            Self::ForeignOperator(operator) => {
                write!(
                    formatter,
                    "operator {operator:?} belongs to another program"
                )
            }
            Self::UnknownOperator(operator) => {
                write!(formatter, "operator {operator:?} is not in this store")
            }
            Self::ForeignCallable(callable) => {
                write!(
                    formatter,
                    "callable declaration {callable:?} belongs to another program"
                )
            }
        }
    }
}

impl Error for OperatorMetadataLookupError {}

/// Immutable, validated metadata for one semantic-program revision.
#[derive(Debug, Eq, PartialEq)]
pub struct OperatorMetadataStore {
    program: SemanticProgramID,
    providers: Vec<OperatorMetadataProvider>,
    closures: Vec<OperatorMetadataClosure>,
    primary_module_closure: OperatorMetadataClosureID,
    module_closures: HashMap<ModuleID, OperatorMetadataClosureID>,
    precedence_groups: Vec<PrecedenceGroup>,
    precedence_group_providers: Vec<Box<[OperatorMetadataProviderID]>>,
    operators: Vec<OperatorDeclaration>,
    operator_providers: Vec<Box<[OperatorMetadataProviderID]>>,
    callables: Vec<Box<[OperatorCallable]>>,
    operator_by_callable: HashMap<DeclContentID, OperatorDeclarationID>,
    reachability: Vec<Vec<bool>>,
    groups_by_closure: Vec<HashMap<String, PrecedenceGroupID>>,
    operators_by_closure: Vec<HashMap<OperatorKey, OperatorDeclarationID>>,
}

/// Fully validated tables transferred atomically from the syntax indexer.
///
/// Bundling the parallel arenas makes their shared-index invariant visible at
/// the sealing boundary: every group and operator has a matching provider-path
/// entry, every operator has one callable slice, and precedence reachability
/// has one square row per group.
struct ValidatedOperatorMetadata {
    program: SemanticProgramID,
    providers: Vec<OperatorMetadataProvider>,
    closures: Vec<OperatorMetadataClosure>,
    primary_closure: OperatorMetadataClosureID,
    module_closures: HashMap<ModuleID, OperatorMetadataClosureID>,
    precedence_groups: Vec<PrecedenceGroup>,
    precedence_group_providers: Vec<Box<[OperatorMetadataProviderID]>>,
    operators: Vec<OperatorDeclaration>,
    operator_providers: Vec<Box<[OperatorMetadataProviderID]>>,
    callables: Vec<Box<[OperatorCallable]>>,
    reachability: Vec<Vec<bool>>,
}

impl OperatorMetadataStore {
    /// Returns the base metadata closure visible from the primary module.
    pub fn primary_module_closure(&self) -> OperatorMetadataClosureID {
        self.primary_module_closure
    }

    /// Returns the base metadata closure visible from one logical module.
    ///
    /// The closure contains that module's providers plus prelude providers.
    /// Import resolution can extend this seam with imported provider closures
    /// without changing provider identity.
    pub fn closure_for_module(&self, module: ModuleID) -> Option<OperatorMetadataClosureID> {
        module
            .belongs_to(self.program)
            .then(|| self.module_closures.get(&module).copied())
            .flatten()
    }

    /// Iterates providers physically owned by one logical module.
    pub fn providers_for_module(
        &self,
        module: ModuleID,
    ) -> impl Iterator<Item = &OperatorMetadataProvider> {
        let known = module.belongs_to(self.program);
        self.providers
            .iter()
            .filter(move |provider| known && provider.source.module() == module)
    }

    /// Resolves a provider identity.
    pub fn provider(
        &self,
        provider: OperatorMetadataProviderID,
    ) -> Result<&OperatorMetadataProvider, OperatorMetadataLookupError> {
        self.provider_index(provider)
            .map(|index| &self.providers[index])
    }

    /// Resolves a provider-closure identity.
    pub fn closure(
        &self,
        closure: OperatorMetadataClosureID,
    ) -> Result<&OperatorMetadataClosure, OperatorMetadataLookupError> {
        self.closure_index(closure)
            .map(|index| &self.closures[index])
    }

    /// Resolves a precedence-group identity.
    pub fn precedence_group(
        &self,
        group: PrecedenceGroupID,
    ) -> Result<&PrecedenceGroup, OperatorMetadataLookupError> {
        self.precedence_group_index(group)
            .map(|index| &self.precedence_groups[index])
    }

    /// Returns providers that expose one precedence-group declaration.
    pub fn precedence_group_providers(
        &self,
        group: PrecedenceGroupID,
    ) -> Result<&[OperatorMetadataProviderID], OperatorMetadataLookupError> {
        self.precedence_group_index(group)
            .map(|index| self.precedence_group_providers[index].as_ref())
    }

    /// Resolves an operator-declaration identity.
    pub fn operator(
        &self,
        operator: OperatorDeclarationID,
    ) -> Result<&OperatorDeclaration, OperatorMetadataLookupError> {
        self.operator_index(operator)
            .map(|index| &self.operators[index])
    }

    /// Returns providers that expose one operator declaration.
    pub fn operator_providers(
        &self,
        operator: OperatorDeclarationID,
    ) -> Result<&[OperatorMetadataProviderID], OperatorMetadataLookupError> {
        self.operator_index(operator)
            .map(|index| self.operator_providers[index].as_ref())
    }

    /// Resolves a unique precedence-group name in one sealed provider closure.
    pub fn precedence_group_named(
        &self,
        closure: OperatorMetadataClosureID,
        name: &str,
    ) -> Result<Option<PrecedenceGroupID>, OperatorMetadataLookupError> {
        let closure_index = self.closure_index(closure)?;
        Ok(self.groups_by_closure[closure_index].get(name).copied())
    }

    /// Resolves one exact operator key in a sealed provider closure.
    pub fn operator_declared(
        &self,
        closure: OperatorMetadataClosureID,
        fixity: OperatorFixity,
        spelling: &str,
    ) -> Result<Option<OperatorDeclarationID>, OperatorMetadataLookupError> {
        let closure_index = self.closure_index(closure)?;
        Ok(self.operators_by_closure[closure_index]
            .get(&OperatorKey::new(fixity, spelling))
            .copied())
    }

    /// Compares two groups through transitive precedence reachability.
    pub fn compare_precedence(
        &self,
        left: PrecedenceGroupID,
        right: PrecedenceGroupID,
    ) -> Result<PrecedenceComparison, OperatorMetadataLookupError> {
        let left_index = self.precedence_group_index(left)?;
        let right_index = self.precedence_group_index(right)?;
        if left == right {
            return Ok(PrecedenceComparison::Equal);
        }
        if self.reachability[left_index][right_index] {
            return Ok(PrecedenceComparison::Higher);
        }
        if self.reachability[right_index][left_index] {
            return Ok(PrecedenceComparison::Lower);
        }
        Ok(PrecedenceComparison::Incomparable)
    }

    /// Returns ordinary callable links attached to one operator identity.
    pub fn callables(
        &self,
        operator: OperatorDeclarationID,
    ) -> Result<&[OperatorCallable], OperatorMetadataLookupError> {
        self.operator_index(operator)
            .map(|index| self.callables[index].as_ref())
    }

    /// Returns the exact operator attached to an exposed callable declaration.
    ///
    /// Substitution environments do not change declaration identity, so a
    /// specialized reference resolves through the same exposed content as its
    /// unspecialized generic shell. A reference whose content or substitution
    /// environment belongs to another program returns
    /// [`OperatorMetadataLookupError::ForeignCallable`].
    pub fn operator_for_callable(
        &self,
        declaration: DeclRef,
    ) -> Result<Option<OperatorDeclarationID>, OperatorMetadataLookupError> {
        if !declaration.content().belongs_to(self.program)
            || !declaration.substitutions().belongs_to(self.program)
        {
            return Err(OperatorMetadataLookupError::ForeignCallable(declaration));
        }
        Ok(self
            .operator_by_callable
            .get(&declaration.content())
            .copied())
    }

    fn from_validated(validated: ValidatedOperatorMetadata) -> Self {
        let ValidatedOperatorMetadata {
            program,
            providers,
            closures,
            primary_closure,
            module_closures,
            precedence_groups,
            precedence_group_providers,
            operators,
            operator_providers,
            callables,
            reachability,
        } = validated;
        assert!(
            providers.iter().enumerate().all(|(index, provider)| {
                provider.id.belongs_to(program) && provider.id.index() == index
            }),
            "sealed metadata providers must form a dense same-program arena"
        );
        assert!(
            closures.iter().enumerate().all(|(index, closure)| {
                closure.id.belongs_to(program)
                    && closure.id.index() == index
                    && closure.providers.iter().all(|provider| {
                        provider.belongs_to(program) && provider.index() < providers.len()
                    })
            }),
            "metadata closures must be dense and contain known same-program providers",
        );
        assert!(
            primary_closure.belongs_to(program)
                && primary_closure.index() < closures.len()
                && module_closures.iter().all(|(module, closure)| {
                    module.belongs_to(program)
                        && closure.belongs_to(program)
                        && closure.index() < closures.len()
                }),
            "distinguished metadata closures must resolve in the sealed store",
        );
        assert_eq!(
            precedence_groups.len(),
            precedence_group_providers.len(),
            "every sealed precedence group must retain its provider paths"
        );
        assert_eq!(
            operators.len(),
            operator_providers.len(),
            "every sealed operator must retain its provider paths"
        );
        assert_eq!(
            operators.len(),
            callables.len(),
            "every sealed operator must own one callable inventory"
        );
        assert!(
            reachability.len() == precedence_groups.len()
                && reachability
                    .iter()
                    .all(|row| row.len() == precedence_groups.len()),
            "sealed precedence reachability must be square over the group arena"
        );
        assert!(
            precedence_groups.iter().enumerate().all(|(index, group)| {
                group.id.belongs_to(program) && group.id.index() == index
            }) && operators.iter().enumerate().all(|(index, operator)| {
                operator.id.belongs_to(program)
                    && operator.id.index() == index
                    && match operator.key.fixity() {
                        OperatorFixity::Infix => operator.precedence_group.is_some(),
                        OperatorFixity::Prefix | OperatorFixity::Postfix => {
                            operator.precedence_group.is_none()
                        }
                    }
                    && operator.precedence_group.is_none_or(|group| {
                        group.belongs_to(program) && group.index() < precedence_groups.len()
                    })
            }),
            "sealed groups and operators must have dense owners and fixity-appropriate shape"
        );
        let primary_module_closure = primary_closure;
        let mut groups_by_closure = Vec::with_capacity(closures.len());
        let mut operators_by_closure = Vec::with_capacity(closures.len());

        for closure in &closures {
            let visible = closure.providers.iter().copied().collect::<HashSet<_>>();
            let groups = precedence_groups
                .iter()
                .zip(&precedence_group_providers)
                .filter(|(_, provider_ids)| provider_ids.iter().any(|id| visible.contains(id)))
                .map(|(group, _)| (group.name.clone(), group.id))
                .collect();
            let declared_operators = operators
                .iter()
                .zip(&operator_providers)
                .filter(|(_, provider_ids)| provider_ids.iter().any(|id| visible.contains(id)))
                .map(|(operator, _)| (operator.key.clone(), operator.id))
                .collect();
            groups_by_closure.push(groups);
            operators_by_closure.push(declared_operators);
        }

        let mut operator_by_callable = HashMap::new();
        for callable in callables.iter().flatten() {
            assert!(
                callable.operator.belongs_to(program)
                    && callable.exposed_declaration.content().belongs_to(program)
                    && callable
                        .exposed_declaration
                        .substitutions()
                        .belongs_to(program)
                    && callable.callable_declaration.content().belongs_to(program)
                    && callable
                        .callable_declaration
                        .substitutions()
                        .belongs_to(program),
                "sealed operator callables must share the metadata store's program owner"
            );
            assert!(
                operator_by_callable
                    .insert(callable.exposed_declaration.content(), callable.operator)
                    .is_none(),
                "one exposed callable declaration cannot implement multiple operator identities"
            );
        }

        Self {
            program,
            providers,
            closures,
            primary_module_closure,
            module_closures,
            precedence_groups,
            precedence_group_providers,
            operators,
            operator_providers,
            callables,
            operator_by_callable,
            reachability,
            groups_by_closure,
            operators_by_closure,
        }
    }

    fn provider_index(
        &self,
        provider: OperatorMetadataProviderID,
    ) -> Result<usize, OperatorMetadataLookupError> {
        if !provider.belongs_to(self.program) {
            return Err(OperatorMetadataLookupError::ForeignProvider(provider));
        }
        self.providers
            .get(provider.index())
            .map(|_| provider.index())
            .ok_or(OperatorMetadataLookupError::UnknownProvider(provider))
    }

    fn closure_index(
        &self,
        closure: OperatorMetadataClosureID,
    ) -> Result<usize, OperatorMetadataLookupError> {
        if !closure.belongs_to(self.program) {
            return Err(OperatorMetadataLookupError::ForeignClosure(closure));
        }
        self.closures
            .get(closure.index())
            .map(|_| closure.index())
            .ok_or(OperatorMetadataLookupError::UnknownClosure(closure))
    }

    fn precedence_group_index(
        &self,
        group: PrecedenceGroupID,
    ) -> Result<usize, OperatorMetadataLookupError> {
        if !group.belongs_to(self.program) {
            return Err(OperatorMetadataLookupError::ForeignPrecedenceGroup(group));
        }
        self.precedence_groups
            .get(group.index())
            .map(|_| group.index())
            .ok_or(OperatorMetadataLookupError::UnknownPrecedenceGroup(group))
    }

    fn operator_index(
        &self,
        operator: OperatorDeclarationID,
    ) -> Result<usize, OperatorMetadataLookupError> {
        if !operator.belongs_to(self.program) {
            return Err(OperatorMetadataLookupError::ForeignOperator(operator));
        }
        self.operators
            .get(operator.index())
            .map(|_| operator.index())
            .ok_or(OperatorMetadataLookupError::UnknownOperator(operator))
    }
}
