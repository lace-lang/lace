//! Checked struct signatures and whole-program value-property closures.
//!
//! Struct indexing establishes nominal identity, flattened field order, and
//! literate provenance without interpreting annotations. This module owns the
//! semantic meaning layered on that representation. A generic declaration is
//! checked once as a rigid template: its field annotations retain the declared
//! telescope, and its source-owned fields and memberwise constructor acquire
//! no per-application identities. Construction and projection derive applied
//! [`StructSignature`] views by substituting one selected canonical
//! environment through that template. Two whole-program queries then analyze
//! the alias-normalized containment graph for runtime-materialization
//! prerequisites and initial copyability of non-generic source structs.
//!
//! Signature checking deliberately does not recurse through nominal fields.
//! That separation permits forward references and retains recursive source as
//! a complete graph for one deterministic strongly-connected-component pass.
//! Runtime readiness diagnoses graph cycles because infinitely nested by-value
//! storage is invalid source. Generic template nodes and edges stop before that
//! source-keyed pass: later instance planning decides closed containment and
//! layout, while source semantics may derive an application-specific signature
//! to prove recursive value properties such as copyability without erasing
//! substitutions.
//! Valid types outside the current backend closure remain checked knowledge and
//! are diagnosed only if Generic LIR is requested.
//!

use std::collections::{HashMap, HashSet};

use super::*;
use crate::nominal_instantiation::{
    AppliedNominalInstantiationError, AppliedNominalInstantiationInvariant,
};

/// One owner-qualified by-value edge in the checked containment graph.
///
/// The field identity supplies source provenance. Stable edge order comes from
/// field declaration order followed by tuple-element preorder; multiple edges
/// may therefore share one field identity. The target is already
/// alias-normalized by signature checking.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct StructContainmentEdge {
    field: FieldID,
    target: StructID,
}

/// Source identity used to bound application-changing copyability recursion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CopyabilityNominalSource {
    Struct(StructID),
    Enum(EnumID),
}

/// One active nominal application on a recursive copyability proof path.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ActiveCopyabilityNominal {
    source: CopyabilityNominalSource,
    checked_type: CheckedTypeTerm,
}

/// Complete alias-normalized graph paired with every checked signature fact.
///
/// Nodes use `StructID::index()` directly. Whole-graph analysis starts only
/// after the scheduler has completed every identity-ordered signature. An
/// absent signature would therefore be an internal scheduling defect rather
/// than recoverable source poison and is not representable here.
///
struct StructContainmentGraph {
    signatures: Vec<StructSignature>,
    edges: Vec<Vec<StructContainmentEdge>>,
    deferred_generic: Vec<bool>,
}

impl StructContainmentGraph {
    /// Builds non-generic nominal edges without classifying primitive fields.
    ///
    /// Generic source templates have no single closed representation. Their
    /// outgoing edges and incoming uses are therefore absent from the source
    /// SCC graph; recursive authority for those applications belongs to the
    /// reachable-instance planner. The retained signature still supports
    /// semantic construction and projection before that later boundary.
    fn new(
        types: &TypeStore,
        signatures: Vec<StructSignature>,
        deferred_generic: Vec<bool>,
    ) -> Self {
        assert_eq!(
            signatures.len(),
            deferred_generic.len(),
            "containment deferral supplies one classification per signature",
        );
        let mut edges = vec![Vec::new(); signatures.len()];

        // Field declaration order followed by recursive tuple-element preorder
        // is the canonical edge order. Retaining it here makes SCC witnesses
        // and the first unsupported path independent of hash-table iteration
        // or source-query demand order.
        //
        for (expected_index, signature) in signatures.iter().enumerate() {
            let owner = signature.structure().index();
            assert_eq!(
                owner, expected_index,
                "containment graphs require signatures in nominal identity order"
            );
            if deferred_generic[owner] {
                continue;
            }
            for field in signature.fields() {
                collect_struct_containment_edges(
                    types,
                    field.checked_type(),
                    field.field(),
                    signatures.len(),
                    &deferred_generic,
                    &mut edges[owner],
                );
            }
        }

        Self {
            signatures,
            edges,
            deferred_generic,
        }
    }

    /// Finds deterministic strongly connected components with Kosaraju's pass.
    ///
    /// Both traversals visit nodes and edges in identity order. Components are
    /// sorted by their least node afterward, making diagnostics stable even if
    /// a later refactor changes the exact DFS finishing order.
    ///
    fn strongly_connected_components(&self) -> Vec<Vec<usize>> {
        let mut visited = vec![false; self.edges.len()];
        let mut finish_order = Vec::with_capacity(self.edges.len());
        for vertex in 0..self.edges.len() {
            finish_containment_vertex(vertex, &self.edges, &mut visited, &mut finish_order);
        }

        let mut reverse_edges = vec![Vec::new(); self.edges.len()];
        for (source, outgoing) in self.edges.iter().enumerate() {
            for edge in outgoing {
                reverse_edges[edge.target.index()].push(source);
            }
        }
        for incoming in &mut reverse_edges {
            incoming.sort_unstable();
            incoming.dedup();
        }

        visited.fill(false);
        let mut components = Vec::new();
        for vertex in finish_order.into_iter().rev() {
            if visited[vertex] {
                continue;
            }
            let mut component = Vec::new();
            collect_reverse_component(vertex, &reverse_edges, &mut visited, &mut component);
            component.sort_unstable();
            components.push(component);
        }
        components.sort_by_key(|component| component[0]);
        components
    }

    /// Returns whether this component requires infinitely recursive storage.
    ///
    fn component_is_cyclic(&self, component: &[usize]) -> bool {
        component.len() > 1
            || self.edges[component[0]]
                .iter()
                .any(|edge| edge.target.index() == component[0])
    }

    /// Selects one stable simple cycle beginning at the component's least node.
    ///
    /// An SCC guarantees a path from the canonical start back to itself. DFS
    /// follows source-order fields and backtracks over already-tried branches,
    /// so the selected witness is deterministic and contains no repeated node
    /// other than its implicit closing return to the start.
    ///
    fn canonical_cycle(&self, component: &[usize]) -> Vec<StructContainmentEdge> {
        let start = component[0];
        let mut in_component = vec![false; self.edges.len()];
        for &vertex in component {
            in_component[vertex] = true;
        }
        let mut on_path = vec![false; self.edges.len()];
        on_path[start] = true;
        let mut path = Vec::new();
        assert!(
            find_cycle_from(
                start,
                start,
                &self.edges,
                &in_component,
                &mut on_path,
                &mut path,
            ),
            "a cyclic strongly connected component has a canonical witness"
        );
        path
    }
}

/// Collects nominal children reached through transparent structural products.
///
/// Tuples and fixed arrays contribute no nominal edge identity of their own, so
/// every nested struct reached through one stored field retains that owning
/// `FieldID`. Array count does not weaken this source-language rule: the
/// reference deliberately keeps by-value containment conservative even for a
/// zero-count product. Element preorder is significant for tuples because it
/// defines deterministic traversal and cycle-witness choice without exposing
/// structural ordinals in field-path evidence. Target pointer pointees
/// deliberately remain outside this by-value walk.
///
fn collect_struct_containment_edges(
    types: &TypeStore,
    checked_type: CheckedTypeTerm,
    field: FieldID,
    structure_count: usize,
    deferred_generic: &[bool],
    edges: &mut Vec<StructContainmentEdge>,
) {
    match types.data(checked_type.type_id()) {
        Some(TypeData::Struct(target)) => {
            let target = target.structure();
            assert!(
                target.index() < structure_count,
                "a checked struct field targets a local indexed nominal identity"
            );
            if !deferred_generic[target.index()] {
                edges.push(StructContainmentEdge { field, target });
            }
        }
        Some(TypeData::Tuple(tuple)) => {
            let tuple = types
                .tuple_type(tuple)
                .expect("a checked tuple type retains program-owned structure");
            for element in tuple.elements() {
                collect_struct_containment_edges(
                    types,
                    *element,
                    field,
                    structure_count,
                    deferred_generic,
                    edges,
                );
            }
        }
        Some(TypeData::Array(array)) => {
            let array = types
                .array_type(array)
                .expect("a checked array type retains program-owned structure");
            collect_struct_containment_edges(
                types,
                array.element(),
                field,
                structure_count,
                deferred_generic,
                edges,
            );
        }
        _ => {}
    }
}

/// Completes the first DFS pass and records vertices after their descendants.
///
fn finish_containment_vertex(
    vertex: usize,
    edges: &[Vec<StructContainmentEdge>],
    visited: &mut [bool],
    finish_order: &mut Vec<usize>,
) {
    if std::mem::replace(&mut visited[vertex], true) {
        return;
    }
    for edge in &edges[vertex] {
        finish_containment_vertex(edge.target.index(), edges, visited, finish_order);
    }
    finish_order.push(vertex);
}

/// Collects one reverse-graph component during the second DFS pass.
///
fn collect_reverse_component(
    vertex: usize,
    reverse_edges: &[Vec<usize>],
    visited: &mut [bool],
    component: &mut Vec<usize>,
) {
    if std::mem::replace(&mut visited[vertex], true) {
        return;
    }
    component.push(vertex);
    for &predecessor in &reverse_edges[vertex] {
        collect_reverse_component(predecessor, reverse_edges, visited, component);
    }
}

/// Searches source-order edges for a simple return path to `start`.
///
fn find_cycle_from(
    vertex: usize,
    start: usize,
    edges: &[Vec<StructContainmentEdge>],
    in_component: &[bool],
    on_path: &mut [bool],
    path: &mut Vec<StructContainmentEdge>,
) -> bool {
    for &edge in &edges[vertex] {
        let target = edge.target.index();
        if !in_component[target] {
            continue;
        }
        path.push(edge);
        if target == start {
            return true;
        }
        if !on_path[target] {
            on_path[target] = true;
            if find_cycle_from(target, start, edges, in_component, on_path, path) {
                return true;
            }
            on_path[target] = false;
        }
        path.pop();
    }
    false
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Proves membership in the currently specified copyable-value closure.
    ///
    /// Whole-program struct membership intentionally classifies rigid generic
    /// templates rather than their applications. This query instead follows an
    /// exact checked type: nominal applications first derive their substituted
    /// signature, then products recursively prove their closed children. Enum
    /// alternatives proven uninhabited impose no copy obligation. An exact
    /// recursive type edge is conservatively outside the closure rather than
    /// assuming an unproved recursive copy operation.
    ///
    /// A zero-count Array is itself copyable because copying it copies no
    /// element, but `[element; 0]` still calls this operation on `element` and
    /// consequently requires the source element type itself to be copyable.
    pub(super) fn checked_type_is_copyable(&mut self, checked_type: CheckedTypeTerm) -> bool {
        let mut completed = HashMap::new();
        let mut active = HashSet::new();
        let mut nominal_path = Vec::new();
        self.prove_checked_type_is_copyable(
            checked_type,
            &mut completed,
            &mut active,
            &mut nominal_path,
        )
    }

    /// Recursively proves one exact type while memoizing shared nominal products.
    fn prove_checked_type_is_copyable(
        &mut self,
        checked_type: CheckedTypeTerm,
        completed: &mut HashMap<CheckedTypeTerm, bool>,
        active: &mut HashSet<CheckedTypeTerm>,
        nominal_path: &mut Vec<ActiveCopyabilityNominal>,
    ) -> bool {
        if let Some(result) = completed.get(&checked_type) {
            return *result;
        }
        if !active.insert(checked_type) {
            return false;
        }

        let result = self.prove_fresh_checked_type_is_copyable(
            checked_type,
            completed,
            active,
            nominal_path,
        );
        assert!(
            active.remove(&checked_type),
            "copyability completion removes its exact active type",
        );
        completed.insert(checked_type, result);
        result
    }

    /// Interprets one previously unseen exact type under the active proof path.
    fn prove_fresh_checked_type_is_copyable(
        &mut self,
        checked_type: CheckedTypeTerm,
        completed: &mut HashMap<CheckedTypeTerm, bool>,
        active: &mut HashSet<CheckedTypeTerm>,
        nominal_path: &mut Vec<ActiveCopyabilityNominal>,
    ) -> bool {
        if checked_type.contains_error() {
            return false;
        }
        if self.types.is_builtin(checked_type, BuiltinType::Unit)
            || self.types.is_builtin(checked_type, BuiltinType::Bool)
            || self.types.is_builtin(checked_type, BuiltinType::Int)
            || self.types.is_builtin(checked_type, BuiltinType::Int32)
        {
            return true;
        }

        match self.types.data(checked_type.type_id()) {
            Some(TypeData::CoreByte | TypeData::CoreString) => true,
            Some(TypeData::TargetCarrier(_) | TypeData::TargetPointer(_)) => true,
            Some(TypeData::Struct(application)) => {
                let entry = ActiveCopyabilityNominal {
                    source: CopyabilityNominalSource::Struct(application.structure()),
                    checked_type,
                };
                if !self.copyability_nominal_descent_is_finite(entry, nominal_path) {
                    return false;
                }
                nominal_path.push(entry);
                let result = match self.instantiate_struct_signature(None, checked_type) {
                    Ok(signature) => signature.fields().iter().all(|field| {
                        self.prove_checked_type_is_copyable(
                            field.checked_type(),
                            completed,
                            active,
                            nominal_path,
                        )
                    }),
                    Err(_) => false,
                };
                assert_eq!(
                    nominal_path.pop(),
                    Some(entry),
                    "struct copyability closes its exact nominal proof frame",
                );
                result
            }
            Some(TypeData::Enum(application)) => {
                let entry = ActiveCopyabilityNominal {
                    source: CopyabilityNominalSource::Enum(application.enum_id()),
                    checked_type,
                };
                if !self.copyability_nominal_descent_is_finite(entry, nominal_path) {
                    return false;
                }
                nominal_path.push(entry);
                let result = match self.instantiate_enum_signature(None, checked_type) {
                    Ok(signature) => {
                        let inhabited = {
                            let analysis =
                                crate::inhabitation::InhabitationAnalysis::with_applications(
                                    &self.types,
                                    &self.declarations,
                                    &self.enums,
                                    &self.structs,
                                    &self.protocols,
                                    &self.semantic_database,
                                    &self.compile_time_terms,
                                );
                            signature
                                .cases()
                                .iter()
                                .map(|case| {
                                    analysis.enum_case_may_be_inhabited(checked_type, case.case())
                                })
                                .collect::<Vec<_>>()
                        };
                        signature
                            .cases()
                            .iter()
                            .zip(inhabited)
                            .filter(|(_, inhabited)| *inhabited)
                            .all(|(case, _)| {
                                case.payload().iter().all(|slot| {
                                    self.prove_checked_type_is_copyable(
                                        slot.checked_type(),
                                        completed,
                                        active,
                                        nominal_path,
                                    )
                                })
                            })
                    }
                    Err(_) => false,
                };
                assert_eq!(
                    nominal_path.pop(),
                    Some(entry),
                    "enum copyability closes its exact nominal proof frame",
                );
                result
            }
            Some(TypeData::Array(array)) => {
                let array = self
                    .types
                    .array_type(array)
                    .expect("copyability follows a program-owned Array");
                let is_empty = matches!(
                    array.count(),
                    CompileTimeNormalForm::Concrete(value)
                        if value
                            .as_signed_integer()
                            .is_some_and(|(_, _, count)| count == 0)
                );
                let element = array.element();
                is_empty
                    || self.prove_checked_type_is_copyable(element, completed, active, nominal_path)
            }
            Some(TypeData::Tuple(tuple)) => {
                let elements = self
                    .types
                    .tuple_type(tuple)
                    .expect("copyability follows a program-owned tuple")
                    .elements()
                    .to_vec();
                elements.into_iter().all(|element| {
                    self.prove_checked_type_is_copyable(element, completed, active, nominal_path)
                })
            }
            _ => false,
        }
    }

    /// Admits repeated nominal sources only when the application gets smaller.
    ///
    /// A finite nested value such as `Box<Box<Int32>>` revisits `Box` while
    /// descending into a type argument of its ancestor and is therefore safe.
    /// A recursive declaration such as `Expand<T> -> Expand<(T, Unit)>` revisits
    /// the source under a type not contained by the ancestor's written
    /// arguments. Rejecting that edge prevents an unbounded family of nominal
    /// applications without mistaking ordinary finite nesting for a cycle.
    fn copyability_nominal_descent_is_finite(
        &self,
        current: ActiveCopyabilityNominal,
        path: &[ActiveCopyabilityNominal],
    ) -> bool {
        path.iter()
            .rev()
            .find(|ancestor| ancestor.source == current.source)
            .is_none_or(|ancestor| {
                self.nominal_arguments_contain(ancestor.checked_type, current.checked_type)
            })
    }

    /// Tests strict structural containment within nominal specialization arguments.
    fn nominal_arguments_contain(&self, nominal: CheckedTypeTerm, needle: CheckedTypeTerm) -> bool {
        let declaration = match self.types.data(nominal.type_id()) {
            Some(TypeData::Struct(application)) => application.declaration(),
            Some(TypeData::Enum(application)) => application.declaration(),
            _ => return false,
        };
        let Some(environment) = self
            .declarations
            .substitution_environment(declaration.substitutions())
        else {
            return false;
        };
        let mut visited = HashSet::new();
        environment.arguments().iter().any(|argument| {
            self.types
                .project_type_normal_form(argument)
                .is_some_and(|argument| self.checked_type_contains(argument, needle, &mut visited))
        })
    }

    /// Searches type-argument structure without expanding nominal fields.
    fn checked_type_contains(
        &self,
        candidate: CheckedTypeTerm,
        needle: CheckedTypeTerm,
        visited: &mut HashSet<CheckedTypeTerm>,
    ) -> bool {
        if candidate == needle {
            return true;
        }
        if !visited.insert(candidate) {
            return false;
        }
        match self.types.data(candidate.type_id()) {
            Some(TypeData::Array(array)) => self
                .types
                .array_type(array)
                .is_some_and(|array| self.checked_type_contains(array.element(), needle, visited)),
            Some(TypeData::Tuple(tuple)) => self.types.tuple_type(tuple).is_some_and(|tuple| {
                tuple
                    .elements()
                    .iter()
                    .any(|element| self.checked_type_contains(*element, needle, visited))
            }),
            Some(TypeData::Struct(application)) => self
                .declarations
                .substitution_environment(application.declaration().substitutions())
                .is_some_and(|environment| {
                    environment.arguments().iter().any(|argument| {
                        self.types
                            .project_type_normal_form(argument)
                            .is_some_and(|argument| {
                                self.checked_type_contains(argument, needle, visited)
                            })
                    })
                }),
            Some(TypeData::Enum(application)) => self
                .declarations
                .substitution_environment(application.declaration().substitutions())
                .is_some_and(|environment| {
                    environment.arguments().iter().any(|argument| {
                        self.types
                            .project_type_normal_form(argument)
                            .is_some_and(|argument| {
                                self.checked_type_contains(argument, needle, visited)
                            })
                    })
                }),
            _ => false,
        }
    }

    /// Demands one complete checked struct signature without forcing layout.
    ///
    pub(super) fn query_struct_signature(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        structure: StructID,
    ) -> StructSignature {
        let query = SemanticQuery::StructSignature(structure);
        let query_span = self.declaration_query_span(query);

        match self.semantic_database.begin(query) {
            semantic_database::SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::StructSignature(signature) = *fact else {
                    panic!("a struct-signature query must cache a struct signature");
                };
                signature
            }
            semantic_database::SemanticQueryEvaluation::Start => {
                let root = self
                    .solver
                    .begin_inference_root(
                        &self.types,
                        parent_root,
                        InferenceRootBoundary::Declaration(
                            query_span.expect("a struct signature retains its declaration span"),
                        ),
                    )
                    .expect("a cold struct-signature query begins one inference root");
                let signature = self.compute_struct_signature(&root, structure);
                let signature = self.finish_declaration_inference(root, query_span, signature);
                self.semantic_database
                    .finish(query, SemanticFact::StructSignature(signature.clone()));
                signature
            }
            semantic_database::SemanticQueryEvaluation::Cycle(cycle) => {
                panic!(
                    "struct-signature queries are acyclic by construction, but observed {:?}",
                    cycle.path()
                );
            }
        }
    }

    /// Resolves every field annotation and derives redundant constructor facts.
    ///
    fn compute_struct_signature(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        structure: StructID,
    ) -> StructSignature {
        let indexed = self
            .indexed_structs
            .iter()
            .find(|indexed| indexed.structure == structure)
            .cloned()
            .expect("a struct-signature query targets indexed struct syntax");
        let definition = self
            .structs
            .definition(structure)
            .expect("signature checking requires a structurally complete definition")
            .clone();
        let content = self
            .declarations
            .content(indexed.content)
            .expect("an indexed struct retains declaration content");
        let DeclContentKind::Struct(struct_content) = content.kind() else {
            panic!("an indexed struct retains nominal struct content");
        };
        debug_assert_eq!(struct_content.struct_id(), structure);
        let (declaration, structure_type, generic_parameters) = if let Some(generic_content) =
            indexed.generic_content
        {
            let generic = self.declarations.reference_to_content(generic_content);
            let generic_signature = self.query_generic_signature(Some(inference_root), generic);
            if generic_signature.contains_error() {
                (
                    generic_signature.inner_declaration(),
                    self.types.error(),
                    generic_signature.parameters().to_vec(),
                )
            } else {
                let arguments = generic_signature
                    .parameters()
                    .iter()
                    .map(|parameter| SpecializationArgument::CompileTime(parameter.term()))
                    .collect::<Vec<_>>();
                let evidence = generic_signature
                    .requirements()
                    .iter()
                    .map(|requirement| ConformanceEvidence::Abstract(requirement.reference()))
                    .collect::<Vec<_>>()
                    .into_boxed_slice();
                let prepared = specialization::prepare_generic_specialization_with_signature(
                    self.specialization_context(),
                    generic,
                    &generic_signature,
                    arguments,
                )
                .expect("a generic's own rigid parameters satisfy its telescope")
                .with_evidence(self.specialization_context(), evidence)
                .expect("a generic's abstract requirements prove its own rigid application");
                let declaration = prepared
                    .commit(&mut self.declarations)
                    .expect("a rigid generic struct application remains committable");
                let selection = self
                    .declarations
                    .select_struct_type(structure, declaration)
                    .expect("the generic frame selects this struct's exact inner content");
                let canonical_name =
                    self.type_presentation
                        .struct_name(&self.types, &self.declarations, &selection);
                let structure_type = self.types.intern_struct_type(
                    selection,
                    canonical_name,
                    &mut self.compile_time_terms,
                );
                (
                    declaration,
                    structure_type,
                    generic_signature.parameters().to_vec(),
                )
            }
        } else {
            let declaration = self.declarations.reference_to_content(indexed.content);
            let structure_type = self
                .types
                .struct_type_for_declaration(structure, declaration)
                .expect("an indexed non-generic struct has one registered nominal type");
            (declaration, structure_type, Vec::new())
        };
        let annotation_scope = indexed.signature_scope;

        // Resolve all fields even after one failure so independent annotation
        // diagnostics survive. Non-data type values receive a field-specific
        // category error and become ordinary poisoned type knowledge.
        //
        let mut checked_field_types = Vec::with_capacity(indexed.fields.len());
        for indexed_field in &indexed.fields {
            assert_eq!(
                (indexed_field.id.owner(), indexed_field.id.ordinal()),
                (structure, checked_field_types.len()),
                "checker-local field syntax must retain store-owned field order"
            );
            let expression = indexed_field.syntax.annotation().expression();
            let mut checked_type = self.resolve_rigid_type_expression(
                inference_root,
                expression,
                annotation_scope,
                &generic_parameters,
            );
            if !checked_type.contains_error() && !self.types.is_data_type(checked_type) {
                let written_type = format_diagnostic_display(&self.types.display(checked_type));
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "stored field annotation must denote a data type",
                        Label::new(
                            expression.span(),
                            format!("`{written_type}` is not a data type"),
                        ),
                    ),
                );
                checked_type = self.types.error();
            }
            checked_field_types.push(checked_type);
        }

        StructSignature::new(
            &self.structs,
            &self.types,
            &definition,
            declaration,
            structure_type,
            checked_field_types,
        )
    }

    /// Instantiates the one rigid source signature for an applied struct type.
    ///
    /// Field and constructor identities remain source-owned. Only the selected
    /// declaration environment, the result type, and recursively substituted
    /// field types vary per application. This view is intentionally derived
    /// from the memoized template rather than rechecking source annotations.
    pub(super) fn instantiate_struct_signature(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        checked_type: CheckedTypeTerm,
    ) -> Result<StructSignature, AppliedNominalInstantiationError> {
        let Some(TypeData::Struct(application)) = self.types.data(checked_type.type_id()) else {
            return Err(AppliedNominalInstantiationError::invariant(
                AppliedNominalInstantiationInvariant::ExpectedStructType { checked_type },
            ));
        };
        let template = self.query_struct_signature(parent_root, application.structure());
        if template.checked_type() == checked_type {
            return Ok(template);
        }

        let environment = CompileTimeNormalizer::new(
            &self.types,
            &self.declarations,
            &self.protocols,
            &self.semantic_database,
            &self.compile_time_terms,
        )
        .environment_for(application.declaration().substitutions())
        .map_err(|source| {
            AppliedNominalInstantiationError::invariant(
                AppliedNominalInstantiationInvariant::NormalizationEnvironment { source },
            )
        })?;
        let mut fields = Vec::with_capacity(template.fields().len());
        for field in template.fields() {
            fields.push(self.instantiate_checked_type(
                parent_root,
                field.checked_type(),
                &environment,
            )?);
        }
        let definition = self
            .structs
            .definition(application.structure())
            .expect("an applied struct retains its source definition")
            .clone();
        Ok(StructSignature::new(
            &self.structs,
            &self.types,
            &definition,
            application.declaration(),
            checked_type,
            fields,
        ))
    }

    /// Demands runtime-materialization knowledge for the complete struct graph.
    ///
    pub(super) fn query_struct_runtime_closure(&mut self) -> StructRuntimeClosure {
        let query = SemanticQuery::StructRuntimeClosure;
        match self.semantic_database.begin(query) {
            semantic_database::SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::StructRuntimeClosure(closure) = *fact else {
                    panic!("a struct-runtime-closure query must cache its closure");
                };
                closure
            }
            semantic_database::SemanticQueryEvaluation::Start => {
                let closure = self.compute_struct_runtime_closure();
                self.semantic_database
                    .finish(query, SemanticFact::StructRuntimeClosure(closure.clone()));
                closure
            }
            semantic_database::SemanticQueryEvaluation::Cycle(cycle) => {
                panic!(
                    "whole-graph runtime analysis cannot re-enter itself: {:?}",
                    cycle.path()
                );
            }
        }
    }

    /// Builds the graph once, diagnoses every cyclic SCC, and folds readiness.
    ///
    fn compute_struct_runtime_closure(&mut self) -> StructRuntimeClosure {
        let graph = self.checked_struct_containment_graph();
        let mut cyclic = vec![false; graph.edges.len()];

        // SCC discovery precedes capability folding. An early unsupported leaf
        // therefore cannot conceal a later source-invalid containment cycle.
        //
        for component in graph.strongly_connected_components() {
            if !graph.component_is_cyclic(&component) {
                continue;
            }
            for &structure in &component {
                cyclic[structure] = true;
            }
            self.emit_struct_containment_cycle(&graph.canonical_cycle(&component));
        }

        let mut memo = vec![None; graph.edges.len()];
        let mut active = vec![false; graph.edges.len()];
        let readiness = (0..graph.edges.len())
            .map(|index| {
                classify_runtime_structure(
                    index,
                    &graph,
                    &cyclic,
                    &self.types,
                    &self.structs,
                    &mut memo,
                    &mut active,
                )
            })
            .collect::<Vec<_>>();
        StructRuntimeClosure::new(&self.structs, readiness)
    }

    /// Demands independent initial copyable-closure membership for all structs.
    ///
    pub(super) fn query_struct_copyable_closure(&mut self) -> StructCopyableClosure {
        let query = SemanticQuery::StructCopyableClosure;
        match self.semantic_database.begin(query) {
            semantic_database::SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::StructCopyableClosure(closure) = *fact else {
                    panic!("a struct-copyable-closure query must cache its closure");
                };
                closure
            }
            semantic_database::SemanticQueryEvaluation::Start => {
                // Runtime analysis owns containment-cycle diagnostics. Recording
                // this dependency also makes query provenance state explicitly
                // that copyability is interpreted only over a validated graph.
                //
                let _runtime = self.query_struct_runtime_closure();
                let closure = self.compute_struct_copyable_closure();
                self.semantic_database
                    .finish(query, SemanticFact::StructCopyableClosure(closure.clone()));
                closure
            }
            semantic_database::SemanticQueryEvaluation::Cycle(cycle) => {
                panic!(
                    "whole-graph copyability analysis cannot re-enter itself: {:?}",
                    cycle.path()
                );
            }
        }
    }

    /// Folds copyability independently from the current backend vocabulary.
    ///
    fn compute_struct_copyable_closure(&mut self) -> StructCopyableClosure {
        let graph = self.checked_struct_containment_graph();
        let mut cyclic = vec![false; graph.edges.len()];
        for component in graph.strongly_connected_components() {
            if graph.component_is_cyclic(&component) {
                for structure in component {
                    cyclic[structure] = true;
                }
            }
        }

        let mut memo = vec![None; graph.edges.len()];
        let mut active = vec![false; graph.edges.len()];
        let membership = (0..graph.edges.len())
            .map(|index| {
                classify_copyable_structure(
                    index,
                    &graph,
                    &cyclic,
                    &self.types,
                    &self.structs,
                    &mut memo,
                    &mut active,
                )
            })
            .collect::<Vec<_>>();
        StructCopyableClosure::new(&self.structs, membership)
    }

    /// Demands every completed signature and assembles canonical containment edges.
    ///
    fn checked_struct_containment_graph(&mut self) -> StructContainmentGraph {
        assert_eq!(
            self.structs.definition_count(),
            self.indexed_structs.len(),
            "whole-graph queries require every indexed struct definition"
        );
        let mut signatures = Vec::with_capacity(self.indexed_structs.len());
        for (expected_index, structure) in
            self.struct_signature_roots.clone().into_iter().enumerate()
        {
            assert_eq!(
                structure.index(),
                expected_index,
                "whole-graph signature roots must cover every struct in identity order"
            );
            let signature = self.query_struct_signature(None, structure);
            signatures.push(signature);
        }
        assert_eq!(
            signatures.len(),
            self.indexed_structs.len(),
            "whole-graph analysis requires one completed signature per indexed struct"
        );
        let deferred_generic = self
            .indexed_structs
            .iter()
            .map(|indexed| indexed.generic_content.is_some())
            .collect();
        StructContainmentGraph::new(&self.types, signatures, deferred_generic)
    }

    /// Emits one stable source diagnostic for a canonical simple cycle witness.
    ///
    fn emit_struct_containment_cycle(&mut self, cycle: &[StructContainmentEdge]) {
        let closing = cycle
            .last()
            .expect("a cyclic component supplies at least one field edge");
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            "recursive by-value struct containment",
            Label::new(
                self.struct_field_type_expression_span(closing.field),
                "this field completes a by-value containment cycle",
            ),
        );

        for edge in &cycle[..cycle.len() - 1] {
            diagnostic = diagnostic.with_secondary_label(Label::new(
                self.struct_field_type_expression_span(edge.field),
                "this field participates earlier in the same cycle",
            ));
        }

        let mut path = cycle
            .iter()
            .map(|edge| {
                self.structs
                    .definition(edge.field.owner())
                    .expect("a containment edge owner remains indexed")
                    .name()
                    .to_owned()
            })
            .collect::<Vec<_>>();
        let start = self
            .structs
            .definition(cycle[0].field.owner())
            .expect("a containment cycle start remains indexed");
        path.push(start.name().to_owned());
        self.emit_diagnostic(
            diagnostic.with_note(format!("containment cycle: {}", path.join(" -> "))),
        );
    }

    /// Returns the exact type-expression extent for one indexed field.
    ///
    /// The checked store retains this narrow provenance independently of the
    /// complete colon annotation, so this diagnostic path is the same one later
    /// lowering capability checks can consume after checker-local syntax has
    /// gone away.
    ///
    fn struct_field_type_expression_span(&self, field: FieldID) -> Span {
        self.structs
            .field(field)
            .expect("a checked containment edge retains its indexed field")
            .type_expression_span()
    }
}

/// Recursively classifies one acyclic root under the runtime-ready closure.
///
fn classify_runtime_structure(
    index: usize,
    graph: &StructContainmentGraph,
    cyclic: &[bool],
    types: &TypeStore,
    structures: &StructStore,
    memo: &mut [Option<StructRuntimeReadiness>],
    active: &mut [bool],
) -> StructRuntimeReadiness {
    // Classification starts by reusing an earlier result or mapping a cycle
    // already diagnosed by the SCC pass to poisoned recovery. The active guard
    // then protects the premise that no recursive edge survived that pass;
    // tripping it is a compiler defect rather than source recovery.
    //
    if let Some(readiness) = &memo[index] {
        return readiness.clone();
    }
    if graph.deferred_generic[index] {
        let readiness = StructRuntimeReadiness::DeferredGeneric;
        memo[index] = Some(readiness.clone());
        return readiness;
    }
    if cyclic[index] {
        let readiness = StructRuntimeReadiness::Poisoned;
        memo[index] = Some(readiness.clone());
        return readiness;
    }
    assert!(
        !std::mem::replace(&mut active[index], true),
        "SCC classification removes every recursive containment edge"
    );

    let signature = &graph.signatures[index];
    let mut first_gap = None;
    let mut has_poisoned_dependency = signature.contains_error();

    // Next, inspect fields in declaration order and tuple elements in preorder.
    // A nominal child contributes its transitive field suffix, while structural
    // tuple layers deliberately add no public path component. Only the first
    // unsupported leaf is retained, but traversal continues so poison from a
    // later child can dominate that backend capability gap.
    //
    for field in signature.fields() {
        match classify_runtime_type(
            field.checked_type(),
            graph,
            cyclic,
            types,
            structures,
            memo,
            active,
        ) {
            RuntimeTypeReadiness::Ready => {}
            RuntimeTypeReadiness::Unsupported {
                field_path,
                unsupported_type,
            } => {
                if first_gap.is_none() {
                    let mut rooted_path = Vec::with_capacity(field_path.len() + 1);
                    rooted_path.push(field.field());
                    rooted_path.extend(field_path);
                    first_gap = Some(StructRuntimeGap::new(
                        structures,
                        types,
                        &graph.signatures,
                        signature.structure(),
                        rooted_path,
                        unsupported_type,
                    ));
                }
            }
            RuntimeTypeReadiness::Poisoned => has_poisoned_dependency = true,
        }
    }

    // Finally, source-invalid poison dominates a capability gap. Reporting an
    // unsupported backend leaf from an already-invalid aggregate would turn a
    // recovery artifact into a second user-facing cause. Healthy roots retain
    // the first ordered gap, or become ready when no such gap exists.
    //
    active[index] = false;
    let readiness = if has_poisoned_dependency {
        StructRuntimeReadiness::Poisoned
    } else if let Some(gap) = first_gap {
        StructRuntimeReadiness::Unsupported(gap)
    } else {
        StructRuntimeReadiness::Ready
    };
    memo[index] = Some(readiness.clone());
    readiness
}

/// Runtime-readiness evidence for one structural type subtree.
///
/// The retained field path begins only after any tuple layers at the current
/// position. An empty path therefore means that the unsupported leaf occurs
/// directly inside the owning field's tuple structure.
///
enum RuntimeTypeReadiness {
    Ready,
    Unsupported {
        field_path: Vec<FieldID>,
        unsupported_type: CheckedTypeTerm,
    },
    Poisoned,
}

/// Classifies one logical type recursively without crossing pointer pointees.
///
/// Readiness here means that the language defines the type as ordinary runtime
/// data; it does not promise that a selected native target publishes every
/// optional physical layout. Native specialization owns that later capability
/// gate, so `Int` remains semantically ready even on an unaudited target.
///
fn classify_runtime_type(
    checked_type: CheckedTypeTerm,
    graph: &StructContainmentGraph,
    cyclic: &[bool],
    types: &TypeStore,
    structures: &StructStore,
    memo: &mut [Option<StructRuntimeReadiness>],
    active: &mut [bool],
) -> RuntimeTypeReadiness {
    if checked_type.contains_error() {
        return RuntimeTypeReadiness::Poisoned;
    }
    if types.is_builtin(checked_type, BuiltinType::Unit)
        || types.is_builtin(checked_type, BuiltinType::Bool)
        || types.is_builtin(checked_type, BuiltinType::Int)
        || types.is_builtin(checked_type, BuiltinType::Int32)
    {
        return RuntimeTypeReadiness::Ready;
    }

    match types.data(checked_type.type_id()) {
        Some(TypeData::CoreByte | TypeData::CoreString | TypeData::Enum(_)) => {
            RuntimeTypeReadiness::Ready
        }
        Some(TypeData::TargetCarrier(_) | TypeData::TargetPointer(_)) => {
            // A pointer value is a ready carrier; its pointee is type evidence,
            // not by-value storage nested inside this aggregate.
            RuntimeTypeReadiness::Ready
        }
        Some(TypeData::Struct(child)) => match classify_runtime_structure(
            child.structure().index(),
            graph,
            cyclic,
            types,
            structures,
            memo,
            active,
        ) {
            StructRuntimeReadiness::Ready => RuntimeTypeReadiness::Ready,
            StructRuntimeReadiness::Unsupported(gap) => RuntimeTypeReadiness::Unsupported {
                field_path: gap.field_path().to_vec(),
                unsupported_type: gap.unsupported_type(),
            },
            StructRuntimeReadiness::DeferredGeneric => RuntimeTypeReadiness::Unsupported {
                field_path: Vec::new(),
                unsupported_type: checked_type,
            },
            StructRuntimeReadiness::Poisoned => RuntimeTypeReadiness::Poisoned,
        },
        Some(TypeData::Tuple(tuple)) => {
            let tuple = types
                .tuple_type(tuple)
                .expect("runtime classification follows a program-owned tuple");
            let mut first_gap = None;
            let mut has_poisoned_element = false;
            for element in tuple.elements() {
                match classify_runtime_type(
                    *element, graph, cyclic, types, structures, memo, active,
                ) {
                    RuntimeTypeReadiness::Ready => {}
                    gap @ RuntimeTypeReadiness::Unsupported { .. } => {
                        if first_gap.is_none() {
                            first_gap = Some(gap);
                        }
                    }
                    RuntimeTypeReadiness::Poisoned => has_poisoned_element = true,
                }
            }
            if has_poisoned_element {
                RuntimeTypeReadiness::Poisoned
            } else {
                first_gap.unwrap_or(RuntimeTypeReadiness::Ready)
            }
        }
        Some(TypeData::Array(array)) => {
            let array = types
                .array_type(array)
                .expect("runtime classification follows a program-owned Array");
            let concrete_count = match array.count() {
                CompileTimeNormalForm::Concrete(value) => {
                    value.as_signed_integer().map(|(_, _, count)| count)
                }
                CompileTimeNormalForm::Neutral(_) | CompileTimeNormalForm::Poisoned { .. } => None,
            };
            match concrete_count {
                Some(0) => RuntimeTypeReadiness::Ready,
                Some(_) => classify_runtime_type(
                    array.element(),
                    graph,
                    cyclic,
                    types,
                    structures,
                    memo,
                    active,
                ),
                None => RuntimeTypeReadiness::Unsupported {
                    field_path: Vec::new(),
                    unsupported_type: checked_type,
                },
            }
        }
        _ if types.is_data_type(checked_type) => RuntimeTypeReadiness::Unsupported {
            field_path: Vec::new(),
            unsupported_type: checked_type,
        },
        _ => RuntimeTypeReadiness::Poisoned,
    }
}

/// Recursively classifies one acyclic root under the initial copyable closure.
///
/// This deliberately repeats the primitive decision instead of consulting
/// runtime readiness. A later runtime-supported but move-only type can then
/// change one property without silently entering the other.
///
fn classify_copyable_structure(
    index: usize,
    graph: &StructContainmentGraph,
    cyclic: &[bool],
    types: &TypeStore,
    structures: &StructStore,
    memo: &mut [Option<StructCopyableClosureMembership>],
    active: &mut [bool],
) -> StructCopyableClosureMembership {
    // As with runtime readiness, memoized and SCC-poisoned results are settled
    // before traversing fields. The active guard asserts that the diagnosed
    // containment graph is now acyclic.
    //
    if let Some(membership) = &memo[index] {
        return membership.clone();
    }
    if graph.deferred_generic[index] {
        let membership = StructCopyableClosureMembership::DeferredGeneric;
        memo[index] = Some(membership.clone());
        return membership;
    }
    if cyclic[index] {
        let membership = StructCopyableClosureMembership::Poisoned;
        memo[index] = Some(membership.clone());
        return membership;
    }
    assert!(
        !std::mem::replace(&mut active[index], true),
        "SCC classification removes every recursive containment edge"
    );

    let signature = &graph.signatures[index];
    let mut first_gap = None;
    let mut has_poisoned_dependency = signature.contains_error();

    // Traverse fields in declaration order and structural elements in
    // preorder. Tuple and Array structure is transparent to the public field
    // path, but each logically present element participates recursively in the
    // copyability proof.
    //
    for field in signature.fields() {
        match classify_copyable_type(
            field.checked_type(),
            graph,
            cyclic,
            types,
            structures,
            memo,
            active,
        ) {
            CopyableTypeMembership::Member => {}
            CopyableTypeMembership::Outside {
                field_path,
                outside_type,
            } => {
                if first_gap.is_none() {
                    let mut rooted_path = Vec::with_capacity(field_path.len() + 1);
                    rooted_path.push(field.field());
                    rooted_path.extend(field_path);
                    first_gap = Some(StructCopyableClosureGap::new(
                        structures,
                        types,
                        &graph.signatures,
                        signature.structure(),
                        rooted_path,
                        outside_type,
                    ));
                }
            }
            CopyableTypeMembership::Poisoned => has_poisoned_dependency = true,
        }
    }

    // Source poison again dominates an incomplete capability proof, avoiding a
    // secondary ownership limitation for a declaration that is already
    // invalid. A healthy root is either outside at its first ordered gap or a
    // member of the initial closure.
    //
    active[index] = false;
    let membership = if has_poisoned_dependency {
        StructCopyableClosureMembership::Poisoned
    } else if let Some(gap) = first_gap {
        StructCopyableClosureMembership::Outside(gap)
    } else {
        StructCopyableClosureMembership::Member
    };
    memo[index] = Some(membership.clone());
    membership
}

/// Copyability evidence for one structural type subtree.
///
enum CopyableTypeMembership {
    Member,
    Outside {
        field_path: Vec<FieldID>,
        outside_type: CheckedTypeTerm,
    },
    Poisoned,
}

/// Classifies one logical type under the initial recursive copyable closure.
///
/// This remains separate from runtime readiness even though the present leaf
/// sets coincide. A later runtime-supported move-only carrier can then change
/// copyability without altering representation readiness. Copyability is also
/// target-independent: it describes language value semantics, while native
/// specialization separately proves that an optional physical carrier exists.
///
fn classify_copyable_type(
    checked_type: CheckedTypeTerm,
    graph: &StructContainmentGraph,
    cyclic: &[bool],
    types: &TypeStore,
    structures: &StructStore,
    memo: &mut [Option<StructCopyableClosureMembership>],
    active: &mut [bool],
) -> CopyableTypeMembership {
    if checked_type.contains_error() {
        return CopyableTypeMembership::Poisoned;
    }
    if types.is_builtin(checked_type, BuiltinType::Unit)
        || types.is_builtin(checked_type, BuiltinType::Bool)
        || types.is_builtin(checked_type, BuiltinType::Int)
        || types.is_builtin(checked_type, BuiltinType::Int32)
    {
        return CopyableTypeMembership::Member;
    }

    match types.data(checked_type.type_id()) {
        Some(TypeData::CoreByte | TypeData::CoreString | TypeData::Enum(_)) => {
            CopyableTypeMembership::Member
        }
        Some(TypeData::TargetCarrier(_) | TypeData::TargetPointer(_)) => {
            // Copying the pointer carrier copies no pointee storage and grants
            // no ownership of the foreign object.
            CopyableTypeMembership::Member
        }
        Some(TypeData::Struct(child)) => match classify_copyable_structure(
            child.structure().index(),
            graph,
            cyclic,
            types,
            structures,
            memo,
            active,
        ) {
            StructCopyableClosureMembership::Member => CopyableTypeMembership::Member,
            StructCopyableClosureMembership::Outside(gap) => CopyableTypeMembership::Outside {
                field_path: gap.field_path().to_vec(),
                outside_type: gap.outside_type(),
            },
            StructCopyableClosureMembership::DeferredGeneric => CopyableTypeMembership::Outside {
                field_path: Vec::new(),
                outside_type: checked_type,
            },
            StructCopyableClosureMembership::Poisoned => CopyableTypeMembership::Poisoned,
        },
        Some(TypeData::Array(array)) => {
            let array = types
                .array_type(array)
                .expect("copyability classification follows a program-owned array");
            let count_is_zero = matches!(
                array.count(),
                CompileTimeNormalForm::Concrete(value)
                    if value
                        .as_signed_integer()
                        .is_some_and(|(_, _, count)| count == 0)
            );
            if count_is_zero {
                // Copying the empty product requires no copy operation for an
                // element. This differs intentionally from conservative
                // containment-cycle detection, which ignores count so source
                // validity cannot depend on a refined layout proof.
                CopyableTypeMembership::Member
            } else {
                classify_copyable_type(
                    array.element(),
                    graph,
                    cyclic,
                    types,
                    structures,
                    memo,
                    active,
                )
            }
        }
        Some(TypeData::Tuple(tuple)) => {
            let tuple = types
                .tuple_type(tuple)
                .expect("copyability classification follows a program-owned tuple");
            let mut first_gap = None;
            let mut has_poisoned_element = false;
            for element in tuple.elements() {
                match classify_copyable_type(
                    *element, graph, cyclic, types, structures, memo, active,
                ) {
                    CopyableTypeMembership::Member => {}
                    gap @ CopyableTypeMembership::Outside { .. } => {
                        if first_gap.is_none() {
                            first_gap = Some(gap);
                        }
                    }
                    CopyableTypeMembership::Poisoned => has_poisoned_element = true,
                }
            }
            if has_poisoned_element {
                CopyableTypeMembership::Poisoned
            } else {
                first_gap.unwrap_or(CopyableTypeMembership::Member)
            }
        }
        _ if types.is_data_type(checked_type) => CopyableTypeMembership::Outside {
            field_path: Vec::new(),
            outside_type: checked_type,
        },
        _ => CopyableTypeMembership::Poisoned,
    }
}
