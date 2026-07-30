//! Declaration-defined implicit-conversion graphs and direct-search plans.
//!
//! [`crate::convertibility`] classifies identity and true-subtype relations
//! that are already known from semantic types. This module owns the separate
//! policy for conversions declared through the compiler-recognized
//! `ImplicitlyConvertibleTo` interface. Keeping those concerns apart is
//! important: a declaration-defined conversion executes code, and neither its
//! discovery nor an explanatory path through other declarations may be
//! mistaken for representation-preserving type evidence.
//!
//! The implementation has two deliberately independent halves:
//!
//! 1. A visibility-scoped graph records closed declaration edges, rejects
//!    strongly connected components, and quarantines every provider belonging
//!    to a diagnosed component.
//! 2. A guarded use-site operation asks conformance resolution for exactly the
//!    requested `Source -> Destination` edge. Only an exact direct result can
//!    produce a prepared witness. If no such edge exists, a separate graph
//!    walk may retain a known multi-edge path solely to improve diagnostics.
//!
//! In particular,
//! [`KnownImplicitConversionPath`] exposes no operation that can construct
//! [`PreparedDirectImplicitConversion`].

use std::collections::VecDeque;

use lace_diagnostics::{Diagnostic, Label, Severity};

use crate::conformance_resolution::{
    PreparedGroundConformanceResolution, PreparedGroundConformanceWitness,
    StructuralProtocolProposition,
};
use crate::solver::ActiveInferenceRoot;
use crate::{
    BuiltinType, CheckedTypeTerm, CompileTimeNormalForm, CompileTimeNormalizer,
    ConformanceResolutionCapability, ConformanceResolutionError, DeclOrigin, DeclRef,
    ImplementationKind, NeutralCompileTimeTerm, ProviderVisibilityContext, ScopeID,
    SemanticChecker, SemanticFact, SemanticQuery,
};

// ## Closed-Type Declaration Graph

/// One closed conversion relationship contributed by a conformance.
///
/// Both endpoints denote exact semantic type values, and the provider has no
/// unresolved declaration parameters. Generic templates do not enter this
/// graph even when their written endpoints happen to be concrete: an unused,
/// uninferred parameter can make such a template inapplicable. They remain
/// protected by the use-site recursion discipline instead. `provider` is the
/// outer conformance-template declaration, not the selected requirement body,
/// because the declaration edge is what participates in graph cycles and owns
/// the source span used to diagnose one.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct ClosedTypeImplicitConversionEdge {
    source_type: CheckedTypeTerm,
    destination_type: CheckedTypeTerm,
    provider: DeclRef,
}

impl ClosedTypeImplicitConversionEdge {
    /// Forms an edge after normalization and compiler-role validation.
    pub(super) fn new(
        source_type: CheckedTypeTerm,
        destination_type: CheckedTypeTerm,
        provider: DeclRef,
    ) -> Self {
        Self {
            source_type,
            destination_type,
            provider,
        }
    }

    /// Returns the type consumed by this declaration-defined operation.
    pub(super) fn source_type(&self) -> CheckedTypeTerm {
        self.source_type
    }

    /// Returns the type produced by this declaration-defined operation.
    pub(super) fn destination_type(&self) -> CheckedTypeTerm {
        self.destination_type
    }

    /// Returns the conformance template that contributed this edge.
    pub(super) fn provider(&self) -> DeclRef {
        self.provider
    }
}

/// One diagnosed strongly connected component of closed-type conversion edges.
///
/// `types` uses deterministic first-edge-appearance order for stable notes.
/// `edges` retains every declaration wholly inside the component, rather than
/// only one representative closed route, so a diagnostic can label every
/// declaration that makes the visible relationship cyclic. A singleton
/// component is cyclic only when its edge list contains a self-loop.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CyclicImplicitConversionComponent {
    types: Box<[CheckedTypeTerm]>,
    edges: Box<[ClosedTypeImplicitConversionEdge]>,
}

impl CyclicImplicitConversionComponent {
    /// Records one component already proven cyclic by graph construction.
    pub(super) fn new(
        types: impl Into<Box<[CheckedTypeTerm]>>,
        edges: impl Into<Box<[ClosedTypeImplicitConversionEdge]>>,
    ) -> Self {
        let types = types.into();
        let edges = edges.into();
        assert!(!types.is_empty(), "a cyclic component contains a type");
        assert!(!edges.is_empty(), "a cyclic component contains an edge");

        Self { types, edges }
    }

    /// Returns every semantic type belonging to the component.
    #[cfg(test)]
    pub(super) fn types(&self) -> &[CheckedTypeTerm] {
        &self.types
    }

    /// Returns every declaration edge internal to the component.
    pub(super) fn edges(&self) -> &[ClosedTypeImplicitConversionEdge] {
        &self.edges
    }
}

/// Providers excluded from direct search because their graph cycle was diagnosed.
///
/// Quarantine is visibility-relative. A prelude edge can be acyclic in the
/// prelude scope yet participate in a cycle after a user module adds a reverse
/// edge. The enclosing graph therefore owns this set instead of placing a
/// context-free invalid bit on the declaration itself.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct ImplicitConversionProviderQuarantine {
    providers: Box<[DeclRef]>,
}

impl ImplicitConversionProviderQuarantine {
    /// Records provider identities in deterministic declaration order.
    pub(super) fn new(providers: impl Into<Box<[DeclRef]>>) -> Self {
        Self {
            providers: providers.into(),
        }
    }

    /// Returns every provider suppressed by an already-owned cycle diagnostic.
    #[cfg(test)]
    pub(super) fn providers(&self) -> &[DeclRef] {
        &self.providers
    }

    /// Reports whether this visibility context may use `provider` as evidence.
    pub(super) fn contains(&self, provider: DeclRef) -> bool {
        self.providers.contains(&provider)
    }
}

/// Immutable closed-type conversion knowledge for one exact provider visibility context.
///
/// Construction starts from the context's complete provider-module closure and
/// within-owner lexical overlay. The graph is rebuilt and cached for that full
/// context rather than extended through lexical-parent links: two sibling
/// modules, or two nested scopes in one owner, may therefore have different
/// cycles and quarantines. Providers in cyclic components move into
/// `quarantine`, while `admissible_edges` remains a DAG suitable for the
/// diagnostic-only path search. Keeping rejected edges out of that graph
/// prevents an error-recovery artifact from being recommended as a useful
/// missing direct relationship.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ImplicitConversionGraph {
    _visibility_scope: ScopeID,
    admissible_edges: Box<[ClosedTypeImplicitConversionEdge]>,
    cyclic_components: Box<[CyclicImplicitConversionComponent]>,
    quarantine: ImplicitConversionProviderQuarantine,
}

impl ImplicitConversionGraph {
    /// Assembles one already-validated visibility-scoped graph fact.
    pub(super) fn new(
        visibility_scope: ScopeID,
        admissible_edges: impl Into<Box<[ClosedTypeImplicitConversionEdge]>>,
        cyclic_components: impl Into<Box<[CyclicImplicitConversionComponent]>>,
        quarantine: ImplicitConversionProviderQuarantine,
    ) -> Self {
        Self {
            _visibility_scope: visibility_scope,
            admissible_edges: admissible_edges.into(),
            cyclic_components: cyclic_components.into(),
            quarantine,
        }
    }

    /// Returns the lexical scope whose complete visible inventory was checked.
    #[cfg(test)]
    pub(super) fn visibility_scope(&self) -> ScopeID {
        self._visibility_scope
    }

    /// Returns the acyclic edges available for explanatory path search.
    pub(super) fn admissible_edges(&self) -> &[ClosedTypeImplicitConversionEdge] {
        &self.admissible_edges
    }

    /// Returns every cyclic component found in this context-relative graph.
    pub(super) fn cyclic_components(&self) -> &[CyclicImplicitConversionComponent] {
        &self.cyclic_components
    }

    /// Returns providers made inadmissible by visible conversion cycles.
    pub(super) fn quarantine(&self) -> &ImplicitConversionProviderQuarantine {
        &self.quarantine
    }
}

/// Builds the static conversion graph for one complete visible edge inventory.
///
/// Input order is semantic only for deterministic presentation. Vertex order
/// follows first appearance, component order follows the first vertex in each
/// component, and edges retain declaration-inventory order. None of those
/// orders grants one conversion provider priority over another.
///
/// Every edge whose endpoints belong to the same cyclic component is removed
/// from `admissible_edges`, and its provider is placed in the context-relative
/// quarantine. Edges entering or leaving a cyclic component do not themselves
/// participate in that component and remain admissible; once the internal
/// edges are removed, the retained graph is a DAG.
pub(super) fn compute_implicit_conversion_graph(
    visibility_scope: ScopeID,
    edges: &[ClosedTypeImplicitConversionEdge],
) -> ImplicitConversionGraph {
    let topology = IndexedConversionTopology::new(edges);
    let cyclic_vertex_components = topology.cyclic_vertex_components();
    let mut cyclic_component_for_vertex = vec![None; topology.types.len()];
    for (component_index, component) in cyclic_vertex_components.iter().enumerate() {
        for vertex in component {
            cyclic_component_for_vertex[*vertex] = Some(component_index);
        }
    }

    let edge_is_cyclic = topology
        .endpoints
        .iter()
        .map(|(source, destination)| {
            cyclic_component_for_vertex[*source].is_some()
                && cyclic_component_for_vertex[*source] == cyclic_component_for_vertex[*destination]
        })
        .collect::<Vec<_>>();
    let cyclic_components = cyclic_vertex_components
        .iter()
        .enumerate()
        .map(|(component_index, vertices)| {
            let types = vertices
                .iter()
                .map(|vertex| topology.types[*vertex])
                .collect::<Vec<_>>()
                .into_boxed_slice();
            let component_edges = edges
                .iter()
                .zip(&topology.endpoints)
                .filter(|(_, (source, destination))| {
                    cyclic_component_for_vertex[*source] == Some(component_index)
                        && cyclic_component_for_vertex[*destination] == Some(component_index)
                })
                .map(|(edge, _)| edge.clone())
                .collect::<Vec<_>>()
                .into_boxed_slice();

            CyclicImplicitConversionComponent::new(types, component_edges)
        })
        .collect::<Vec<_>>()
        .into_boxed_slice();

    let mut quarantined_providers = Vec::new();
    let mut admissible_edges = Vec::new();
    for (edge, is_cyclic) in edges.iter().zip(edge_is_cyclic) {
        if is_cyclic {
            if !quarantined_providers.contains(&edge.provider()) {
                quarantined_providers.push(edge.provider());
            }
        } else {
            admissible_edges.push(edge.clone());
        }
    }

    ImplicitConversionGraph::new(
        visibility_scope,
        admissible_edges.into_boxed_slice(),
        cyclic_components,
        ImplicitConversionProviderQuarantine::new(quarantined_providers.into_boxed_slice()),
    )
}

/// Vertex-indexed view used by both SCC discovery and diagnostic path search.
///
/// Semantic type handles intentionally do not implement `Ord`: their identity
/// is meaningful, but no ordering among unrelated types carries language
/// meaning. This view instead interns vertices by first edge appearance and
/// preserves input edge order in every adjacency list.
struct IndexedConversionTopology<'edges> {
    edges: &'edges [ClosedTypeImplicitConversionEdge],
    types: Vec<CheckedTypeTerm>,
    endpoints: Vec<(usize, usize)>,
    outgoing_edges: Vec<Vec<usize>>,
}

impl<'edges> IndexedConversionTopology<'edges> {
    fn new(edges: &'edges [ClosedTypeImplicitConversionEdge]) -> Self {
        let mut types = Vec::<CheckedTypeTerm>::new();
        let mut endpoints = Vec::with_capacity(edges.len());
        for edge in edges {
            let source = Self::intern_type(&mut types, edge.source_type());
            let destination = Self::intern_type(&mut types, edge.destination_type());
            endpoints.push((source, destination));
        }

        let mut outgoing_edges = vec![Vec::new(); types.len()];
        for (edge_index, (source, _)) in endpoints.iter().copied().enumerate() {
            outgoing_edges[source].push(edge_index);
        }

        Self {
            edges,
            types,
            endpoints,
            outgoing_edges,
        }
    }

    fn intern_type(types: &mut Vec<CheckedTypeTerm>, checked_type: CheckedTypeTerm) -> usize {
        types
            .iter()
            .position(|known| *known == checked_type)
            .unwrap_or_else(|| {
                let index = types.len();
                types.push(checked_type);
                index
            })
    }

    fn type_index(&self, checked_type: CheckedTypeTerm) -> Option<usize> {
        self.types.iter().position(|known| *known == checked_type)
    }

    /// Returns only components that contain a directed cycle.
    fn cyclic_vertex_components(&self) -> Vec<Vec<usize>> {
        let mut search = StronglyConnectedComponentSearch::new(self);
        for vertex in 0..self.types.len() {
            if search.indices[vertex].is_none() {
                search.visit(vertex);
            }
        }

        let mut components = search
            .components
            .into_iter()
            .filter(|component| self.component_is_cyclic(component))
            .collect::<Vec<_>>();
        for component in &mut components {
            component.sort_unstable();
        }
        components.sort_by_key(|component| {
            *component
                .first()
                .expect("an SCC search never produces an empty component")
        });
        components
    }

    fn component_is_cyclic(&self, component: &[usize]) -> bool {
        component.len() > 1
            || component.first().is_some_and(|vertex| {
                self.outgoing_edges[*vertex]
                    .iter()
                    .any(|edge| self.endpoints[*edge].1 == *vertex)
            })
    }
}

/// Tarjan state for one deterministic depth-first SCC traversal.
struct StronglyConnectedComponentSearch<'graph, 'edges> {
    graph: &'graph IndexedConversionTopology<'edges>,
    next_index: usize,
    indices: Vec<Option<usize>>,
    low_links: Vec<usize>,
    stack: Vec<usize>,
    on_stack: Vec<bool>,
    components: Vec<Vec<usize>>,
}

impl<'graph, 'edges> StronglyConnectedComponentSearch<'graph, 'edges> {
    fn new(graph: &'graph IndexedConversionTopology<'edges>) -> Self {
        Self {
            graph,
            next_index: 0,
            indices: vec![None; graph.types.len()],
            low_links: vec![0; graph.types.len()],
            stack: Vec::new(),
            on_stack: vec![false; graph.types.len()],
            components: Vec::new(),
        }
    }

    fn visit(&mut self, vertex: usize) {
        let vertex_index = self.next_index;
        self.next_index += 1;
        self.indices[vertex] = Some(vertex_index);
        self.low_links[vertex] = vertex_index;
        self.stack.push(vertex);
        self.on_stack[vertex] = true;

        for edge in &self.graph.outgoing_edges[vertex] {
            let destination = self.graph.endpoints[*edge].1;
            match self.indices[destination] {
                None => {
                    self.visit(destination);
                    self.low_links[vertex] =
                        self.low_links[vertex].min(self.low_links[destination]);
                }
                Some(destination_index) if self.on_stack[destination] => {
                    self.low_links[vertex] = self.low_links[vertex].min(destination_index);
                }
                Some(_) => {}
            }
        }

        if self.low_links[vertex] != vertex_index {
            return;
        }

        let mut component = Vec::new();
        loop {
            let member = self
                .stack
                .pop()
                .expect("an SCC root remains on the active Tarjan stack");
            self.on_stack[member] = false;
            component.push(member);
            if member == vertex {
                break;
            }
        }
        self.components.push(component);
    }
}

// ## Diagnostic-Only Indirect Paths

/// A known multi-edge route retained only to explain a missing direct edge.
///
/// Construction requires at least two edges whose adjacent endpoints match.
/// The route is never a convertibility witness and carries no conformance
/// recipe that could be committed. Its only consumers should format the
/// involved types and label the provider declarations in a diagnostic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct KnownImplicitConversionPath {
    edges: Box<[ClosedTypeImplicitConversionEdge]>,
}

impl KnownImplicitConversionPath {
    /// Records a validated transitive route after exact direct lookup failed.
    pub(super) fn new(edges: impl Into<Box<[ClosedTypeImplicitConversionEdge]>>) -> Self {
        let edges = edges.into();
        assert!(
            edges.len() >= 2,
            "an indirect conversion path must contain at least two edges"
        );
        assert!(
            edges
                .windows(2)
                .all(|pair| { pair[0].destination_type() == pair[1].source_type() }),
            "adjacent indirect conversion edges must share an endpoint"
        );

        Self { edges }
    }

    /// Returns the declaration edges in traversal order for diagnostics.
    pub(super) fn edges(&self) -> &[ClosedTypeImplicitConversionEdge] {
        &self.edges
    }

    /// Returns the originally supplied source type.
    pub(super) fn source_type(&self) -> CheckedTypeTerm {
        self.edges
            .first()
            .expect("an indirect path contains at least two edges")
            .source_type()
    }

    /// Returns the requested destination type.
    pub(super) fn destination_type(&self) -> CheckedTypeTerm {
        self.edges
            .last()
            .expect("an indirect path contains at least two edges")
            .destination_type()
    }
}

// ## Re-Entrant Direct Search

/// One normalized direct-conversion goal at an exact visibility boundary.
///
/// Normal forms preserve concrete and rigid generic arguments uniformly. The
/// checked visibility context retains both the lexical overlay and its owning
/// module closure because equal endpoint terms may see different provider
/// inventories in sibling modules or different nested scopes.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct ImplicitConversionSearchKey {
    visibility: ProviderVisibilityContext,
    source: CompileTimeNormalForm,
    destination: CompileTimeNormalForm,
}

impl ImplicitConversionSearchKey {
    /// Forms a key after both checked endpoints have been normalized.
    pub(super) fn new(
        visibility: ProviderVisibilityContext,
        source: CompileTimeNormalForm,
        destination: CompileTimeNormalForm,
    ) -> Self {
        Self {
            visibility,
            source,
            destination,
        }
    }
}

/// A closed sequence of goals discovered by guarded use-site search.
///
/// The final key repeats the first. This value is diagnostic provenance, not a
/// semantic-query cycle: conversion search may execute inside speculative
/// solver worlds and therefore must not memoize a tentative answer globally.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RecursiveImplicitConversionSearch {
    goals: Box<[ImplicitConversionSearchKey]>,
}

impl RecursiveImplicitConversionSearch {
    /// Returns the closed goal path in evaluation order.
    pub(super) fn goals(&self) -> &[ImplicitConversionSearchKey] {
        &self.goals
    }
}

/// Stack discipline shared by nested conversion-provider searches.
///
/// One checker-owned session follows the actual conversion-search call stack,
/// including generic or conditional provider work triggered by a parent goal.
/// Every production lookup pairs explicit `enter` and `exit` operations before
/// it returns to overload selection, so a rejected candidate cannot leave an
/// ambient goal that poisons a later probe.
#[derive(Default)]
pub(super) struct ImplicitConversionSearchSession {
    active_goals: Vec<ImplicitConversionSearchKey>,
}

impl ImplicitConversionSearchSession {
    /// Creates an empty direct-search ancestry.
    pub(super) fn new() -> Self {
        Self::default()
    }

    /// Pushes one goal unless it repeats an active normalized request.
    pub(super) fn enter(
        &mut self,
        key: ImplicitConversionSearchKey,
    ) -> Result<(), RecursiveImplicitConversionSearch> {
        if let Some(cycle_start) = self.active_goals.iter().position(|active| active == &key) {
            let mut goals = self.active_goals[cycle_start..].to_vec();
            goals.push(key);
            return Err(RecursiveImplicitConversionSearch {
                goals: goals.into_boxed_slice(),
            });
        }

        self.active_goals.push(key);
        Ok(())
    }

    /// Pops the exact goal after its direct search finishes or is rejected.
    pub(super) fn exit(&mut self, key: &ImplicitConversionSearchKey) {
        let active = self
            .active_goals
            .pop()
            .expect("a guarded conversion search must retain its active goal");
        assert_eq!(
            &active, key,
            "conversion search goals preserve strict stack order"
        );
    }
}

// ## Exact Direct Resolution

/// Solver-free evidence prepared for one exact declaration-defined edge.
///
/// No proposition, substitution frame, or conformance witness has entered an
/// append-only semantic store yet. The enclosing overload candidate may
/// discard this plan, while a selected coercion can commit it exactly once.
pub(super) struct PreparedDirectImplicitConversion {
    source_type: CheckedTypeTerm,
    destination_type: CheckedTypeTerm,
    conformance: Box<PreparedGroundConformanceWitness>,
}

impl PreparedDirectImplicitConversion {
    /// Retains an exact unique conformance recipe after direct lookup.
    pub(super) fn new(
        source_type: CheckedTypeTerm,
        destination_type: CheckedTypeTerm,
        conformance: Box<PreparedGroundConformanceWitness>,
    ) -> Self {
        Self {
            source_type,
            destination_type,
            conformance,
        }
    }

    /// Returns the checked source endpoint.
    pub(super) fn source_type(&self) -> CheckedTypeTerm {
        self.source_type
    }

    /// Returns the checked destination endpoint.
    pub(super) fn destination_type(&self) -> CheckedTypeTerm {
        self.destination_type
    }

    /// Returns the template identity selected before candidate commitment.
    pub(super) fn source_template(&self) -> DeclRef {
        self.conformance.source_template()
    }

    /// Releases the exact conformance recipe to the selected coercion.
    pub(super) fn into_conformance(self) -> Box<PreparedGroundConformanceWitness> {
        self.conformance
    }
}

/// Why exact direct lookup could not yet establish an admissible edge.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum DirectImplicitConversionIndeterminacy {
    /// The shared conformance matcher cannot yet inspect this semantic shape.
    UnsupportedCapability(ConformanceResolutionCapability),
    /// One potentially applicable generic provider retained unresolved inference.
    Candidate { provider: DeclRef },
}

/// A diagnostic-free negative outcome of exact direct conversion lookup.
///
/// Keeping these cases out of [`PreparedDirectImplicitConversion`] prevents
/// both error recovery and diagnostic path discovery from masquerading as
/// evidence. Speculative overload checking may retain any variant and discard
/// it without publishing diagnostics or semantic-store entries.
#[derive(Debug)]
pub(super) enum DirectImplicitConversionFailure {
    /// No exact provider exists; a known longer route may explain the omission.
    MissingDirectEdge {
        known_path: Option<KnownImplicitConversionPath>,
    },
    /// More than one exact provider is applicable and no ranking rule selects one.
    Ambiguous { providers: Box<[DeclRef]> },
    /// The same normalized request re-entered before its outer search completed.
    Recursive(RecursiveImplicitConversionSearch),
    /// A conversion requirement body selected its own unfinished template.
    RecursiveProvider { provider: DeclRef },
    /// A prior SCC diagnostic quarantined the otherwise relevant direct provider.
    Quarantined { providers: Box<[DeclRef]> },
    /// Available semantic machinery cannot yet decide one candidate.
    Indeterminate(DirectImplicitConversionIndeterminacy),
    /// An earlier source error poisoned an endpoint or required declaration fact.
    Poisoned,
}

/// The complete result of asking for one exact user-defined conversion edge.
pub(super) enum DirectImplicitConversionResolution {
    /// Exactly one admissible provider produced a commit-ready witness recipe.
    Unique(PreparedDirectImplicitConversion),
    /// No trustworthy direct witness may be constructed for the stated reason.
    Failure(DirectImplicitConversionFailure),
}

// ## Checker Integration

impl SemanticChecker<'_> {
    /// Demands immutable closed-type conversion knowledge for one checked use site.
    ///
    /// Conformance resolution supplies the complete owner-selected module
    /// closure plus its within-owner lexical overlay. Building from that one
    /// inventory prevents lexical parent links from accidentally importing a
    /// sibling module and keeps graph validation aligned with exact direct
    /// conformance lookup. It does not inspect function bodies or begin a
    /// solver world.
    pub(super) fn query_implicit_conversion_graph(
        &mut self,
        visibility: ProviderVisibilityContext,
    ) -> ImplicitConversionGraph {
        let visibility_scope = visibility.lexical_scope();
        if let Some(graph) = self.implicit_conversion_graphs.get(&visibility) {
            return graph.clone();
        }

        let visible_providers = self
            .visible_conformance_declarations(visibility)
            .unwrap_or_else(|error| {
                panic!(
                    "checked conversion visibility {visibility:?} must enumerate providers: {error}"
                )
            });
        let graph = self.compute_implicit_conversion_graph(visibility_scope, &visible_providers);
        self.diagnose_implicit_conversion_cycles(graph.cyclic_components());
        let previous = self
            .implicit_conversion_graphs
            .insert(visibility, graph.clone());
        assert!(previous.is_none(), "a conversion graph is published once");

        graph
    }

    /// Extracts closed type edges from one complete visible provider inventory.
    ///
    /// The provider will read only completed implementation signatures and
    /// conformance templates. Exact normalized endpoints become edges when the
    /// type store can authenticate both as already-registered checked types;
    /// generic propositions remain outside the static graph. This admits
    /// structural and nominal applications without flattening their identity
    /// or publishing speculative types. SCC analysis computes a quarantine for
    /// this exact visibility context, while diagnostic emission remains the
    /// surrounding query's responsibility.
    fn compute_implicit_conversion_graph(
        &self,
        visibility_scope: ScopeID,
        visible_providers: &[DeclRef],
    ) -> ImplicitConversionGraph {
        let Some(role) = self
            .compiler_prelude_roles
            .map(|roles| roles.implicit_conversion())
        else {
            return compute_implicit_conversion_graph(visibility_scope, &[]);
        };
        let mut edges = Vec::new();

        for provider in visible_providers {
            let Some(signature_record) = self
                .semantic_database
                .record(SemanticQuery::ImplementationSignature(*provider))
            else {
                continue;
            };
            let SemanticFact::ImplementationSignature(signature) = signature_record.fact() else {
                unreachable!("an implementation-signature query stores its own fact")
            };
            if signature.kind() != ImplementationKind::Conformance
                || !signature.parameters().is_empty()
            {
                continue;
            }
            let Some(template_record) = self
                .semantic_database
                .record(SemanticQuery::ConformanceTemplate(*provider))
            else {
                continue;
            };
            let SemanticFact::ConformanceTemplate(template) = template_record.fact() else {
                unreachable!("a conformance-template query stores its own fact")
            };
            let Some(template) = template else {
                continue;
            };
            let Some(proposition) = self.protocols.proposition(template.proposition()) else {
                continue;
            };
            if proposition.constructor() != role.constructor() {
                continue;
            }
            let requirement_is_mapped =
                template.requirement_implementations().iter().any(|entry| {
                    entry.requirement().content() == role.conversion_requirement().content()
                });
            if !requirement_is_mapped {
                continue;
            }
            let [source, destination] = proposition.arguments() else {
                continue;
            };
            let (Some(source_type), Some(destination_type)) = (
                self.types.project_type_normal_form(source),
                self.types.project_type_normal_form(destination),
            ) else {
                continue;
            };
            edges.push(ClosedTypeImplicitConversionEdge::new(
                source_type,
                destination_type,
                template.declaration(),
            ));
        }

        compute_implicit_conversion_graph(visibility_scope, &edges)
    }

    /// Emits one declaration-owned diagnostic for each distinct cyclic component.
    ///
    /// Keeping reporting outside graph construction makes the algorithm pure
    /// enough for focused tests. The same provider component may appear in a
    /// module-root context and several nested overlays, so a canonical exact-
    /// declaration key suppresses repeated reports without turning quarantine
    /// into a program-global validity bit. Every component edge contributes its
    /// provider declaration span; source order affects presentation only.
    fn diagnose_implicit_conversion_cycles(
        &mut self,
        components: &[CyclicImplicitConversionComponent],
    ) {
        for component in components {
            let mut providers = Vec::new();
            for provider in component
                .edges()
                .iter()
                .map(ClosedTypeImplicitConversionEdge::provider)
            {
                if !providers.contains(&provider) {
                    providers.push(provider);
                }
            }
            let mut cycle_key = providers.clone();
            cycle_key.sort_by_key(|provider| provider.content().index());
            cycle_key.dedup();
            if !self
                .diagnosed_implicit_conversion_cycles
                .insert(cycle_key.into_boxed_slice())
            {
                continue;
            }
            let provider_labels = providers
                .into_iter()
                .filter_map(|provider| {
                    let binding_id = self.declarations.content(provider.content())?.binding();
                    let binding = self.declarations.binding(binding_id)?;
                    let span = self
                        .declarations
                        .declaration_span_for_binding(binding_id)
                        .or_else(|| self.declarations.diagnostic_span_for_binding(binding_id))?;
                    let is_user = matches!(binding.origin(), DeclOrigin::Source(_));
                    Some((provider, span, is_user))
                })
                .collect::<Vec<_>>();
            let Some(primary_index) = provider_labels
                .iter()
                .position(|(_, _, is_user)| *is_user)
                .or_else(|| (!provider_labels.is_empty()).then_some(0))
            else {
                continue;
            };
            let (_, primary_span, _) = provider_labels[primary_index];
            let mut diagnostic = Diagnostic::new(
                Severity::Error,
                "implicit conversion declarations form a cycle",
                Label::new(
                    primary_span,
                    "this declaration participates in the conversion cycle",
                ),
            );
            for (index, (_, span, _)) in provider_labels.iter().enumerate() {
                if index != primary_index {
                    diagnostic = diagnostic.with_secondary_label(Label::new(
                        *span,
                        "this declaration also participates in the conversion cycle",
                    ));
                }
            }
            self.emit_diagnostic(diagnostic);
        }
    }

    /// Prepares one exact declaration-defined conversion without committing it.
    ///
    /// This operation normalizes the endpoints, enters the checker-wide search
    /// ancestry, rejects quarantined providers, and asks conformance resolution
    /// only for the exact `Source: ImplicitlyConvertibleTo<Destination>`
    /// proposition. Intermediate graph nodes are never consulted while evidence
    /// is being prepared.
    pub(super) fn prepare_direct_implicit_conversion(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        visibility: ProviderVisibilityContext,
        source_type: CheckedTypeTerm,
        destination_type: CheckedTypeTerm,
    ) -> DirectImplicitConversionResolution {
        let Some(role) = self
            .compiler_prelude_roles
            .map(|roles| roles.implicit_conversion())
        else {
            return DirectImplicitConversionResolution::Failure(
                DirectImplicitConversionFailure::MissingDirectEdge { known_path: None },
            );
        };
        for argument in [source_type, destination_type] {
            let Ok(classifier) = self.types.most_specific_type_of(argument) else {
                return DirectImplicitConversionResolution::Failure(
                    DirectImplicitConversionFailure::Indeterminate(
                        DirectImplicitConversionIndeterminacy::UnsupportedCapability(
                            ConformanceResolutionCapability::ConcreteSpecialization,
                        ),
                    ),
                );
            };
            if self.types.is_error(classifier) {
                return DirectImplicitConversionResolution::Failure(
                    DirectImplicitConversionFailure::Poisoned,
                );
            }
            if !self.types.is_builtin(classifier, BuiltinType::Type) {
                return DirectImplicitConversionResolution::Failure(
                    DirectImplicitConversionFailure::MissingDirectEdge { known_path: None },
                );
            }
        }
        let normalized_arguments = {
            let normalizer = CompileTimeNormalizer::new(
                &self.types,
                &self.declarations,
                &self.protocols,
                &self.semantic_database,
                &self.compile_time_terms,
            );
            let environment = normalizer.empty_environment();
            let source = normalizer.normalize(source_type.as_compile_time_term(), &environment);
            let destination =
                normalizer.normalize(destination_type.as_compile_time_term(), &environment);
            match (source, destination) {
                (Ok(source), Ok(destination)) => [source, destination],
                (Err(_), _) | (_, Err(_)) => {
                    return DirectImplicitConversionResolution::Failure(
                        DirectImplicitConversionFailure::Indeterminate(
                            DirectImplicitConversionIndeterminacy::UnsupportedCapability(
                                ConformanceResolutionCapability::ConcreteSpecialization,
                            ),
                        ),
                    );
                }
            }
        };
        if normalized_arguments
            .iter()
            .any(|argument| matches!(argument, CompileTimeNormalForm::Poisoned { .. }))
        {
            return DirectImplicitConversionResolution::Failure(
                DirectImplicitConversionFailure::Poisoned,
            );
        }

        let graph = self.query_implicit_conversion_graph(visibility);
        if let Some(provider) = self
            .active_implicit_conversion_providers
            .iter()
            .rev()
            .copied()
            .find(|provider| {
                let Some(record) = self
                    .semantic_database
                    .record(SemanticQuery::ConformanceTemplate(*provider))
                else {
                    return false;
                };
                let SemanticFact::ConformanceTemplate(Some(template)) = record.fact() else {
                    return false;
                };
                self.protocols
                    .proposition(template.proposition())
                    .is_some_and(|proposition| {
                        if proposition.constructor() != role.constructor()
                            || proposition.arguments().len() != normalized_arguments.len()
                        {
                            return false;
                        }
                        proposition
                            .arguments()
                            .iter()
                            .zip(&normalized_arguments)
                            .all(|(pattern, goal)| {
                                if pattern == goal {
                                    return true;
                                }
                                matches!(
                                    (pattern, goal),
                                    (
                                        CompileTimeNormalForm::Neutral(
                                            NeutralCompileTimeTerm::RigidParameter(pattern),
                                        ),
                                        CompileTimeNormalForm::Neutral(
                                            NeutralCompileTimeTerm::RigidParameter(goal),
                                        ),
                                    ) if pattern.content() == goal.content()
                                )
                            })
                    })
            })
        {
            return DirectImplicitConversionResolution::Failure(
                DirectImplicitConversionFailure::RecursiveProvider { provider },
            );
        }
        let key = ImplicitConversionSearchKey::new(
            visibility,
            normalized_arguments[0].clone(),
            normalized_arguments[1].clone(),
        );
        if let Err(recursive) = self.implicit_conversion_search.enter(key.clone()) {
            return DirectImplicitConversionResolution::Failure(
                DirectImplicitConversionFailure::Recursive(recursive),
            );
        }
        let proposition =
            StructuralProtocolProposition::new(role.constructor(), normalized_arguments.clone());
        let resolution = match self.prepare_structural_conformance_resolution(
            parent_root,
            visibility,
            proposition,
        ) {
            Ok(PreparedGroundConformanceResolution::Unique(conformance)) => {
                let prepared = PreparedDirectImplicitConversion::new(
                    source_type,
                    destination_type,
                    conformance,
                );
                let provider = prepared.source_template();
                if self
                    .active_implicit_conversion_providers
                    .contains(&provider)
                {
                    DirectImplicitConversionResolution::Failure(
                        DirectImplicitConversionFailure::RecursiveProvider { provider },
                    )
                } else if graph.quarantine().contains(provider) {
                    DirectImplicitConversionResolution::Failure(
                        DirectImplicitConversionFailure::Quarantined {
                            providers: Box::new([provider]),
                        },
                    )
                } else {
                    DirectImplicitConversionResolution::Unique(prepared)
                }
            }
            Ok(PreparedGroundConformanceResolution::Unsatisfied) => {
                DirectImplicitConversionResolution::Failure(
                    DirectImplicitConversionFailure::MissingDirectEdge {
                        known_path: explain_missing_direct_conversion(
                            &graph,
                            source_type,
                            destination_type,
                        ),
                    },
                )
            }
            Ok(PreparedGroundConformanceResolution::Ambiguous { implementations }) => {
                let quarantined = implementations
                    .iter()
                    .copied()
                    .filter(|provider| graph.quarantine().contains(*provider))
                    .collect::<Vec<_>>();
                if quarantined.is_empty() {
                    DirectImplicitConversionResolution::Failure(
                        DirectImplicitConversionFailure::Ambiguous {
                            providers: implementations,
                        },
                    )
                } else {
                    DirectImplicitConversionResolution::Failure(
                        DirectImplicitConversionFailure::Quarantined {
                            providers: quarantined.into_boxed_slice(),
                        },
                    )
                }
            }
            Err(ConformanceResolutionError::PoisonedPrerequisite) => {
                DirectImplicitConversionResolution::Failure(
                    DirectImplicitConversionFailure::Poisoned,
                )
            }
            Err(ConformanceResolutionError::UnsupportedCapability { capability }) => {
                DirectImplicitConversionResolution::Failure(
                    DirectImplicitConversionFailure::Indeterminate(
                        DirectImplicitConversionIndeterminacy::UnsupportedCapability(capability),
                    ),
                )
            }
            Err(ConformanceResolutionError::IndeterminateCandidate { implementation }) => {
                DirectImplicitConversionResolution::Failure(
                    DirectImplicitConversionFailure::Indeterminate(
                        DirectImplicitConversionIndeterminacy::Candidate {
                            provider: implementation,
                        },
                    ),
                )
            }
            Err(error) => panic!(
                "checked implicit-conversion lookup formed an invalid conformance request: {error}"
            ),
        };
        self.implicit_conversion_search.exit(&key);
        resolution
    }

    /// Identifies every conversion template whose selected body is this function.
    ///
    /// A lexical fallback may satisfy several conformances, while a direct
    /// member normally satisfies only its enclosing one. Returning the complete
    /// declaration set ensures that neither mapping form can use unfinished
    /// evidence from any template whose implementation body it is defining.
    /// The shared conformance enumerator is essential here: a nested provider
    /// outside the function's lexical overlay and a provider in a sibling
    /// module must not create a false self-dependency.
    pub(super) fn implicit_conversion_providers_for_function(
        &self,
        indexed: crate::IndexedFunction<'_>,
    ) -> Vec<DeclRef> {
        // First establish that the indexed declaration is an ordinary function
        // that could serve as an executable conversion body. Its exact body
        // scope and the compiler-known conversion role define the later query.
        let Some(role) = self
            .compiler_prelude_roles
            .map(|roles| roles.implicit_conversion())
        else {
            return Vec::new();
        };
        let Some(function_content) = self.declarations.content(indexed.function_content) else {
            return Vec::new();
        };
        let crate::DeclContentKind::Function(function) = function_content.kind() else {
            return Vec::new();
        };
        let body_scope = function.body_scope();

        // Self-dependency is possible only through providers visible from this
        // body. Derive the authenticated lexical/module context and enumerate
        // its shared module roots plus owner-local lexical overlays; scanning
        // every program declaration would incorrectly admit sibling providers.
        let visibility = self.provider_visibility_context(body_scope);
        let visible_implementations = self
            .visible_conformance_declarations(visibility)
            .unwrap_or_else(|error| {
                panic!(
                    "checked conversion function visibility {visibility:?} must enumerate providers: {error}"
                )
            });

        // Retain completed templates for the exact conversion protocol role
        // only when their conversion-requirement mapping selects this indexed
        // function identity. A fallback body may satisfy several templates, so
        // deduplicate the exact template declaration without ranking providers.
        let mut providers = Vec::new();
        for provider in visible_implementations {
            let Some(record) = self
                .semantic_database
                .record(SemanticQuery::ConformanceTemplate(provider))
            else {
                continue;
            };
            let SemanticFact::ConformanceTemplate(Some(template)) = record.fact() else {
                continue;
            };
            let Some(proposition) = self.protocols.proposition(template.proposition()) else {
                continue;
            };
            if proposition.constructor() != role.constructor() {
                continue;
            }
            let implements_this_body =
                template
                    .requirement_implementations()
                    .iter()
                    .any(|mapping| {
                        let selected = mapping.implementation().content();
                        mapping.requirement().content() == role.conversion_requirement().content()
                            && (selected == indexed.exposed_content
                                || selected == indexed.function_content
                                || indexed.generic_content == Some(selected))
                    });
            if implements_this_body && !providers.contains(&template.declaration()) {
                providers.push(template.declaration());
            }
        }
        providers
    }
}

/// Finds a deterministic known route only after exact direct lookup failed.
///
/// The implementation may traverse only `graph.admissible_edges()` and may
/// return only the diagnostic-only path representation. It must not call
/// conformance resolution, enter a solver world, intern a proposition, or
/// construct conversion evidence.
pub(super) fn explain_missing_direct_conversion(
    graph: &ImplicitConversionGraph,
    source_type: CheckedTypeTerm,
    destination_type: CheckedTypeTerm,
) -> Option<KnownImplicitConversionPath> {
    if source_type == destination_type {
        return None;
    }

    let topology = IndexedConversionTopology::new(graph.admissible_edges());
    let source = topology.type_index(source_type)?;
    let destination = topology.type_index(destination_type)?;
    let mut predecessor = vec![None::<(usize, usize)>; topology.types.len()];
    let mut distance = vec![None::<usize>; topology.types.len()];
    let mut worklist = VecDeque::from([source]);
    distance[source] = Some(0);

    while let Some(vertex) = worklist.pop_front() {
        let current_distance = distance[vertex].expect("a queued path vertex retains its distance");
        for edge_index in &topology.outgoing_edges[vertex] {
            let next = topology.endpoints[*edge_index].1;

            // A known path is useful only when it explains missing *direct*
            // evidence. Ignore a one-edge answer even if a caller violates the
            // intended post-refutation sequencing of this operation.
            if current_distance == 0 && next == destination {
                continue;
            }
            if distance[next].is_some() {
                continue;
            }

            predecessor[next] = Some((vertex, *edge_index));
            distance[next] = Some(current_distance + 1);
            if next == destination {
                let mut path_edges = Vec::new();
                let mut cursor = destination;
                while cursor != source {
                    let (previous, path_edge) = predecessor[cursor]
                        .expect("a reached destination retains its predecessor chain");
                    path_edges.push(topology.edges[path_edge].clone());
                    cursor = previous;
                }
                path_edges.reverse();
                return Some(KnownImplicitConversionPath::new(
                    path_edges.into_boxed_slice(),
                ));
            }
            worklist.push_back(next);
        }
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::identity::{DeclContentID, SemanticProgramID, SubstitutionEnvironmentID};
    use crate::modules::{ModuleProviderClosureStore, SemanticModuleLayout};
    use crate::types::{TypeStore, UniverseLevel};
    use crate::{ConcreteValue, DeclarationIndex};

    struct GraphFixture {
        program: SemanticProgramID,
        scope: ScopeID,
        visibility: ProviderVisibilityContext,
        types: TypeStore,
    }

    impl GraphFixture {
        fn new() -> Self {
            let program = SemanticProgramID::fresh();
            let layout = SemanticModuleLayout::new(program, false, []);
            let declarations = DeclarationIndex::new_with_module_layout(program, &layout);
            let provider_closures = ModuleProviderClosureStore::from_layout(&layout);
            let scope = declarations.module_scope();
            let visibility = provider_closures
                .visibility_context(&declarations, scope)
                .expect("the test primary scope owns one provider closure");
            Self {
                program,
                scope,
                visibility,
                types: TypeStore::new(program),
            }
        }

        fn provider(&self, index: usize) -> DeclRef {
            DeclRef::new(
                DeclContentID::new(self.program, index),
                SubstitutionEnvironmentID::new(self.program, 0),
            )
        }

        fn edge(
            &self,
            source_type: CheckedTypeTerm,
            destination_type: CheckedTypeTerm,
            provider_index: usize,
        ) -> ClosedTypeImplicitConversionEdge {
            ClosedTypeImplicitConversionEdge::new(
                source_type,
                destination_type,
                self.provider(provider_index),
            )
        }
    }

    fn providers(edges: &[ClosedTypeImplicitConversionEdge]) -> Vec<DeclRef> {
        edges
            .iter()
            .map(ClosedTypeImplicitConversionEdge::provider)
            .collect()
    }

    #[test]
    fn a_self_loop_is_quarantined_without_discarding_adjacent_dag_edges() {
        let fixture = GraphFixture::new();
        let unit = fixture.types.unit();
        let int = fixture.types.int();
        let int32 = fixture.types.int32();
        let edges = [
            fixture.edge(unit, unit, 0),
            fixture.edge(unit, int, 1),
            fixture.edge(int, int32, 2),
        ];

        let graph = compute_implicit_conversion_graph(fixture.scope, &edges);

        assert_eq!(graph.visibility_scope(), fixture.scope);
        let [component] = graph.cyclic_components() else {
            panic!("the concrete self-loop should form one cyclic component");
        };
        assert_eq!(component.types(), &[unit]);
        assert_eq!(providers(component.edges()), vec![fixture.provider(0)]);
        assert_eq!(graph.quarantine().providers(), &[fixture.provider(0)]);
        assert_eq!(
            providers(graph.admissible_edges()),
            vec![fixture.provider(1), fixture.provider(2)],
            "acyclic edges incident on the rejected vertex remain useful graph knowledge"
        );
    }

    #[test]
    fn a_multi_node_scc_quarantines_every_internal_provider_in_input_order() {
        let fixture = GraphFixture::new();
        let int = fixture.types.int();
        let int32 = fixture.types.int32();
        let unit = fixture.types.unit();
        let type_classifier = fixture.types.type_classifier();
        let edges = [
            fixture.edge(int, int32, 0),
            fixture.edge(int32, unit, 1),
            fixture.edge(unit, int, 2),
            fixture.edge(unit, type_classifier, 3),
        ];

        let graph = compute_implicit_conversion_graph(fixture.scope, &edges);

        let [component] = graph.cyclic_components() else {
            panic!("the three mutually reachable types should form one SCC");
        };
        assert_eq!(component.types(), &[int, int32, unit]);
        assert_eq!(
            providers(component.edges()),
            vec![
                fixture.provider(0),
                fixture.provider(1),
                fixture.provider(2)
            ]
        );
        assert_eq!(
            graph.quarantine().providers(),
            &[
                fixture.provider(0),
                fixture.provider(1),
                fixture.provider(2)
            ]
        );
        assert_eq!(
            providers(graph.admissible_edges()),
            vec![fixture.provider(3)]
        );
    }

    #[test]
    fn parallel_edges_inside_an_scc_quarantine_every_provider() {
        let fixture = GraphFixture::new();
        let int = fixture.types.int();
        let int32 = fixture.types.int32();
        let unit = fixture.types.unit();
        let edges = [
            fixture.edge(int, int32, 0),
            fixture.edge(int, int32, 1),
            fixture.edge(int32, int, 2),
            fixture.edge(int, unit, 3),
        ];

        let graph = compute_implicit_conversion_graph(fixture.scope, &edges);

        let [component] = graph.cyclic_components() else {
            panic!("the reverse edge should place both parallel providers in one SCC");
        };
        assert_eq!(
            providers(component.edges()),
            vec![
                fixture.provider(0),
                fixture.provider(1),
                fixture.provider(2)
            ]
        );
        assert_eq!(
            graph.quarantine().providers(),
            &[
                fixture.provider(0),
                fixture.provider(1),
                fixture.provider(2)
            ],
            "provider quarantine is declaration-based rather than endpoint-deduplicated"
        );
        assert_eq!(
            providers(graph.admissible_edges()),
            vec![fixture.provider(3)]
        );
    }

    #[test]
    fn indirect_path_search_chooses_the_first_deterministic_shortest_route() {
        let fixture = GraphFixture::new();
        let source = fixture.types.int32();
        let first_intermediate = fixture.types.int();
        let second_intermediate = fixture.types.unit();
        let destination = fixture.types.type_classifier();
        let longer_intermediate = fixture.types.universe(UniverseLevel::new(1));
        let edges = [
            fixture.edge(source, first_intermediate, 0),
            fixture.edge(source, second_intermediate, 1),
            fixture.edge(first_intermediate, destination, 2),
            fixture.edge(second_intermediate, destination, 3),
            fixture.edge(first_intermediate, longer_intermediate, 4),
            fixture.edge(longer_intermediate, destination, 5),
        ];
        let graph = compute_implicit_conversion_graph(fixture.scope, &edges);

        let path = explain_missing_direct_conversion(&graph, source, destination)
            .expect("two known shortest paths should provide diagnostic context");

        assert_eq!(path.source_type(), source);
        assert_eq!(path.destination_type(), destination);
        assert_eq!(
            providers(path.edges()),
            vec![fixture.provider(0), fixture.provider(2)],
            "BFS should prefer the first equal-length route induced by declaration order"
        );

        let direct_only = [fixture.edge(source, destination, 6)];
        let direct_graph = compute_implicit_conversion_graph(fixture.scope, &direct_only);
        assert!(
            explain_missing_direct_conversion(&direct_graph, source, destination).is_none(),
            "a one-edge route is direct evidence, not an explanatory transitive path"
        );
    }

    #[test]
    fn direct_search_reentry_returns_one_closed_normalized_goal_path() {
        let fixture = GraphFixture::new();
        let source = CompileTimeNormalForm::Concrete(ConcreteValue::type_value(
            fixture.types.int32().type_id(),
        ));
        let destination = CompileTimeNormalForm::Concrete(ConcreteValue::type_value(
            fixture.types.int().type_id(),
        ));
        let key = ImplicitConversionSearchKey::new(fixture.visibility, source, destination);
        let mut search = ImplicitConversionSearchSession::new();

        search
            .enter(key.clone())
            .expect("the outer goal itself is not recursive");
        let recursive = search
            .enter(key.clone())
            .expect_err("the nested equal goal must be rejected");

        assert_eq!(recursive.goals(), &[key.clone(), key.clone()]);
        search.exit(&key);
        search
            .enter(key.clone())
            .expect("a completed search must leave no stale re-entry state");
        search.exit(&key);
    }
}
