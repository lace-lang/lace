//! Syntax-backed operator-metadata indexing, validation, and sealing.
//!
//! This module owns unfinished state. It allocates stable identities before
//! resolving any names and records every physical provider path to a syntax
//! occurrence. Sealing then projects those paths through the semantic module
//! closures, validates names and precedence independently in each closure, and
//! consumes all CST borrows when it produces the immutable public store.
//!
//! Physical provider paths preserve chunk-level source provenance; they do not
//! confer visibility. This separation lets every operator consumer use the
//! same module-closure identity as conformances and conversions, while keeping
//! duplicate and cycle diagnostics anchored in exact operator syntax.

use std::collections::{BTreeSet, HashMap, HashSet};

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{
    FunctionSignatureSyntax, InfixOperatorDeclarationSyntax, OperatorFixity,
    PrecedenceAssociativitySyntax, PrecedenceGroupClauseSyntax, PrecedenceGroupDeclarationSyntax,
};

use crate::modules::ModuleProviderClosureStore;
use crate::{
    DeclRef, ModuleID, ModuleProviderClosureID, OperatorDeclarationID, OperatorMetadataProviderID,
    PrecedenceGroupID, SemanticProgramID,
};

use super::precedence_graph::PrecedenceGraphValidation;
use super::{
    OperatorCallable, OperatorCallableRole, OperatorDeclaration, OperatorKey,
    OperatorMetadataProvider, OperatorMetadataProviderSource, OperatorMetadataStore,
    OperatorProviderProjection, PrecedenceAssociativity, PrecedenceGroup,
    ValidatedOperatorMetadata,
};

/// Ordinary callable identity retained before metadata resolution.
pub(crate) struct OperatorCallableSource<'syntax> {
    signature: &'syntax FunctionSignatureSyntax,
    exposed_declaration: DeclRef,
    callable_declaration: DeclRef,
    role: OperatorCallableRole,
    declaration_span: Span,
}

impl<'syntax> OperatorCallableSource<'syntax> {
    pub(crate) fn new(
        signature: &'syntax FunctionSignatureSyntax,
        exposed_declaration: DeclRef,
        callable_declaration: DeclRef,
        role: OperatorCallableRole,
        declaration_span: Span,
    ) -> Self {
        assert!(
            signature.fixity_modifier().is_some(),
            "operator callable indexing requires a fixity-modified signature"
        );
        Self {
            signature,
            exposed_declaration,
            callable_declaration,
            role,
            declaration_span,
        }
    }
}

struct PrecedenceGroupShell<'syntax> {
    id: PrecedenceGroupID,
    module: ModuleID,
    syntax: &'syntax PrecedenceGroupDeclarationSyntax,
    providers: Vec<OperatorMetadataProviderID>,
}

struct OperatorDeclarationShell<'syntax> {
    id: OperatorDeclarationID,
    module: ModuleID,
    syntax: &'syntax InfixOperatorDeclarationSyntax,
    providers: Vec<OperatorMetadataProviderID>,
}

struct OperatorCallableShell<'syntax> {
    module: ModuleID,
    source: OperatorCallableSource<'syntax>,
    providers: Vec<OperatorMetadataProviderID>,
}

#[derive(Clone, Copy)]
enum Resolution<Identity> {
    Unique(Identity),
    Poisoned,
}

type PrecedenceEdge = (usize, usize);
type ClosureResolutions<Key, Identity> = Vec<HashMap<Key, Resolution<Identity>>>;

/// Validated group records plus the graph facts needed by operator sealing.
struct PrecedenceValidation {
    groups: Vec<Option<PrecedenceGroup>>,
    poisoned_group_indexes: HashSet<usize>,
    graphs: Vec<PrecedenceGraphValidation>,
}

/// Normalized precedence relations contributed inside one shared closure.
struct ClosurePrecedenceEdges {
    normalized: BTreeSet<PrecedenceEdge>,
    anchors: HashMap<PrecedenceEdge, Vec<Span>>,
}

/// Operator records and the arena indexes unavailable to callable linking.
struct OperatorValidation {
    operators: Vec<Option<OperatorDeclaration>>,
    invalid_operator_indexes: HashSet<usize>,
}

/// Complete unresolved inventory for the current semantic-program revision.
///
/// Every declaration shell receives its final owner-qualified ID immediately.
/// Forward references therefore resolve after indexing without reallocating or
/// choosing meaning from declaration order.
pub(crate) struct OperatorMetadataIndexer<'syntax> {
    program: SemanticProgramID,
    providers: Vec<OperatorMetadataProvider>,
    precedence_groups: Vec<PrecedenceGroupShell<'syntax>>,
    precedence_group_by_span: HashMap<(ModuleID, Span), usize>,
    operators: Vec<OperatorDeclarationShell<'syntax>>,
    operator_by_span: HashMap<(ModuleID, Span), usize>,
    callables: Vec<OperatorCallableShell<'syntax>>,
    callable_by_declaration: HashMap<DeclRef, usize>,
    callable_by_span: HashMap<(ModuleID, Span), usize>,
}

impl<'syntax> OperatorMetadataIndexer<'syntax> {
    pub(crate) fn new(program: SemanticProgramID) -> Self {
        Self {
            program,
            providers: Vec::new(),
            precedence_groups: Vec::new(),
            precedence_group_by_span: HashMap::new(),
            operators: Vec::new(),
            operator_by_span: HashMap::new(),
            callables: Vec::new(),
            callable_by_declaration: HashMap::new(),
            callable_by_span: HashMap::new(),
        }
    }

    /// Allocates one provider before traversing its declarations.
    pub(crate) fn register_provider(
        &mut self,
        source: OperatorMetadataProviderSource,
    ) -> OperatorMetadataProviderID {
        let id = OperatorMetadataProviderID::new(self.program, self.providers.len());
        self.providers.push(OperatorMetadataProvider { id, source });
        id
    }

    /// Indexes or re-exposes one precedence-group syntax occurrence.
    pub(crate) fn index_precedence_group(
        &mut self,
        provider: OperatorMetadataProviderID,
        syntax: &'syntax PrecedenceGroupDeclarationSyntax,
    ) -> PrecedenceGroupID {
        self.assert_provider(provider);
        let module = self.provider_module(provider);
        if let Some(index) = self
            .precedence_group_by_span
            .get(&(module, syntax.span()))
            .copied()
        {
            add_provider_path(&mut self.precedence_groups[index].providers, provider);
            return self.precedence_groups[index].id;
        }

        let id = PrecedenceGroupID::new(self.program, self.precedence_groups.len());
        self.precedence_group_by_span
            .insert((module, syntax.span()), self.precedence_groups.len());
        self.precedence_groups.push(PrecedenceGroupShell {
            id,
            module,
            syntax,
            providers: vec![provider],
        });
        id
    }

    /// Indexes or re-exposes one operator-declaration syntax occurrence.
    pub(crate) fn index_operator(
        &mut self,
        provider: OperatorMetadataProviderID,
        syntax: &'syntax InfixOperatorDeclarationSyntax,
    ) -> OperatorDeclarationID {
        self.assert_provider(provider);
        let module = self.provider_module(provider);
        if let Some(index) = self.operator_by_span.get(&(module, syntax.span())).copied() {
            add_provider_path(&mut self.operators[index].providers, provider);
            return self.operators[index].id;
        }

        let id = OperatorDeclarationID::new(self.program, self.operators.len());
        self.operator_by_span
            .insert((module, syntax.span()), self.operators.len());
        self.operators.push(OperatorDeclarationShell {
            id,
            module,
            syntax,
            providers: vec![provider],
        });
        id
    }

    /// Attaches an ordinarily indexed callable to its unresolved exact key.
    pub(crate) fn index_callable(
        &mut self,
        provider: OperatorMetadataProviderID,
        source: OperatorCallableSource<'syntax>,
    ) {
        self.assert_provider(provider);
        let module = self.provider_module(provider);
        if let Some(index) = self
            .callable_by_declaration
            .get(&source.exposed_declaration)
            .copied()
        {
            let existing = &mut self.callables[index];
            assert_eq!(
                existing.source.declaration_span, source.declaration_span,
                "one exposed callable must retain one source occurrence"
            );
            assert_eq!(
                existing.source.callable_declaration, source.callable_declaration,
                "one exposed callable must retain one wrapped declaration"
            );
            assert_eq!(
                existing.source.role, source.role,
                "one callable occurrence must retain one source role"
            );
            add_provider_path(&mut existing.providers, provider);
            return;
        }

        assert!(
            self.callable_by_span
                .insert((module, source.declaration_span), self.callables.len())
                .is_none(),
            "one operator-callable source occurrence must have one exposed declaration"
        );
        self.callable_by_declaration
            .insert(source.exposed_declaration, self.callables.len());
        self.callables.push(OperatorCallableShell {
            module,
            source,
            providers: vec![provider],
        });
    }

    /// Adds another provider path to an already indexed callable occurrence.
    ///
    /// Ordinary declaration indexing deduplicates repeated presentations before
    /// it can rebuild declaration references. The metadata inventory still
    /// needs to retain every provider path, so this operation reconnects the
    /// repeated source span to the callable shell allocated on its first visit.
    pub(crate) fn reexpose_callable(
        &mut self,
        provider: OperatorMetadataProviderID,
        declaration_span: Span,
    ) {
        self.assert_provider(provider);
        let module = self.provider_module(provider);
        let index = self
            .callable_by_span
            .get(&(module, declaration_span))
            .copied()
            .expect("a repeated operator callable must have been indexed on its first visit");
        add_provider_path(&mut self.callables[index].providers, provider);
    }

    /// Validates every shared module-provider closure and discards syntax borrows.
    ///
    /// Invalid metadata returns all independent root diagnostics. No partially
    /// sealed store is published, although validation continues internally to
    /// find unrelated declaration errors in the same source. `primary_module`
    /// controls only duplicate-label presentation: when source conflicts with
    /// an imported provider, the source occurrence owns the primary label.
    pub(crate) fn seal(
        self,
        module_closures: &ModuleProviderClosureStore,
        primary_module: ModuleID,
    ) -> Result<OperatorMetadataStore, Vec<Diagnostic>> {
        assert!(
            primary_module.belongs_to(self.program),
            "operator metadata diagnostic policy requires this program's primary module",
        );
        let mut diagnostics = Vec::new();
        let provider_projections = self.project_operator_providers(module_closures);
        let group_resolution = self.classify_precedence_group_names(
            &provider_projections,
            primary_module,
            &mut diagnostics,
        );
        let precedence = self.validate_precedence(
            module_closures,
            &provider_projections,
            &group_resolution,
            &mut diagnostics,
        );
        let operator_resolution =
            self.classify_operator_keys(&provider_projections, primary_module, &mut diagnostics);
        let operator_validation = self.validate_operator_declarations(
            module_closures,
            &group_resolution,
            &operator_resolution,
            &precedence.poisoned_group_indexes,
            &mut diagnostics,
        );
        let callables = self.validate_operator_callables(
            module_closures,
            &operator_resolution,
            &operator_validation.invalid_operator_indexes,
            &mut diagnostics,
        );

        if !diagnostics.is_empty() {
            return Err(diagnostics);
        }

        Ok(self.into_store(
            provider_projections,
            group_resolution,
            operator_resolution,
            precedence,
            operator_validation,
            callables,
        ))
    }

    fn provider_module(&self, provider: OperatorMetadataProviderID) -> ModuleID {
        self.providers[provider.index()].source.module()
    }

    /// Projects physical source providers through the shared module closures.
    ///
    /// The semantic module layer has already decided transitive module
    /// membership. Operator sealing performs only the representation-specific
    /// second step: selecting chunks whose owning module belongs to each shared
    /// closure.
    fn project_operator_providers(
        &self,
        module_closures: &ModuleProviderClosureStore,
    ) -> Vec<OperatorProviderProjection> {
        module_closures
            .iter()
            .map(|closure| {
                let provider_modules = closure
                    .provider_modules()
                    .iter()
                    .copied()
                    .collect::<HashSet<_>>();
                let providers = self
                    .providers
                    .iter()
                    .filter(|provider| provider_modules.contains(&provider.source.module()))
                    .map(|provider| provider.id)
                    .collect::<Vec<_>>()
                    .into_boxed_slice();
                OperatorProviderProjection {
                    module_closure: closure.id(),
                    providers,
                }
            })
            .collect()
    }

    /// Checks associativity, directed relations, and cycles in dependency order.
    fn validate_precedence(
        &self,
        module_closures: &ModuleProviderClosureStore,
        provider_projections: &[OperatorProviderProjection],
        group_resolution: &ClosureResolutions<String, PrecedenceGroupID>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> PrecedenceValidation {
        let mut poisoned_groups = HashSet::new();
        let groups = self.validate_associativity(
            module_closures,
            group_resolution,
            &mut poisoned_groups,
            diagnostics,
        );
        let edges_by_closure = self.collect_precedence_edges(
            module_closures,
            provider_projections,
            group_resolution,
            &mut poisoned_groups,
            diagnostics,
        );
        let graphs =
            self.validate_precedence_cycles(&edges_by_closure, &mut poisoned_groups, diagnostics);

        PrecedenceValidation {
            groups,
            poisoned_group_indexes: poisoned_groups,
            graphs,
        }
    }

    /// Normalizes each unique group's optional associativity declaration.
    fn validate_associativity(
        &self,
        module_closures: &ModuleProviderClosureStore,
        group_resolution: &ClosureResolutions<String, PrecedenceGroupID>,
        poisoned_groups: &mut HashSet<usize>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Vec<Option<PrecedenceGroup>> {
        let mut groups = vec![None; self.precedence_groups.len()];

        for shell in &self.precedence_groups {
            let owner_closure = module_closures
                .closure_for_module(shell.module)
                .expect("every operator metadata shell belongs to an ordinary module")
                .id();
            if !matches!(
                resolve_in_closure(group_resolution, owner_closure, shell.syntax.name().text()),
                Some(Resolution::Unique(id)) if *id == shell.id
            ) {
                continue;
            }

            let mut associativity = None;
            let mut first_associativity_span = None;
            for clause in shell.syntax.body().clauses() {
                let PrecedenceGroupClauseSyntax::Associativity(clause) = clause else {
                    continue;
                };
                let value = match clause.value() {
                    PrecedenceAssociativitySyntax::Left(_) => PrecedenceAssociativity::Left,
                    PrecedenceAssociativitySyntax::Right(_) => PrecedenceAssociativity::Right,
                    PrecedenceAssociativitySyntax::None(_) => PrecedenceAssociativity::None,
                };
                if let Some(first_span) = first_associativity_span {
                    diagnostics.push(
                        Diagnostic::new(
                            Severity::Error,
                            format!(
                                "precedence group `{}` has multiple associativity clauses",
                                shell.syntax.name().text()
                            ),
                            Label::new(
                                clause.value().token().span(),
                                "associativity was already declared for this group",
                            ),
                        )
                        .with_secondary_label(Label::new(first_span, "first declared here")),
                    );
                    poisoned_groups.insert(shell.id.index());
                } else {
                    associativity = Some(value);
                    first_associativity_span = Some(clause.value().token().span());
                }
            }

            groups[shell.id.index()] = Some(PrecedenceGroup {
                id: shell.id,
                name: shell.syntax.name().text().to_owned(),
                associativity: associativity.unwrap_or(PrecedenceAssociativity::None),
                declaration_span: shell.syntax.span(),
            });
        }

        groups
    }

    /// Resolves visible relations independently in every shared module closure.
    ///
    /// Written anchors remain separate from the edge set so repeated and
    /// inverse-spelled relations are semantically idempotent without losing the
    /// source locations needed to explain a later cycle.
    fn collect_precedence_edges(
        &self,
        module_closures: &ModuleProviderClosureStore,
        provider_projections: &[OperatorProviderProjection],
        group_resolution: &ClosureResolutions<String, PrecedenceGroupID>,
        poisoned_groups: &mut HashSet<usize>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Vec<ClosurePrecedenceEdges> {
        provider_projections
            .iter()
            .map(|projection| {
                let closure = projection.module_closure;
                let visible_providers =
                    projection.providers.iter().copied().collect::<HashSet<_>>();
                let mut normalized = BTreeSet::new();
                let mut anchors = HashMap::<PrecedenceEdge, Vec<Span>>::new();

                for shell in self.precedence_groups.iter().filter(|shell| {
                    shell
                        .providers
                        .iter()
                        .any(|provider| visible_providers.contains(provider))
                }) {
                    if !matches!(
                        resolve_in_closure(
                            group_resolution,
                            closure,
                            shell.syntax.name().text(),
                        ),
                        Some(Resolution::Unique(id)) if *id == shell.id
                    ) {
                        continue;
                    }
                    let owner_closure = module_closures
                        .closure_for_module(shell.module)
                        .expect("every precedence shell belongs to an ordinary module")
                        .id();
                    for clause in shell.syntax.body().clauses() {
                        let (names, source_is_higher) = match clause {
                            PrecedenceGroupClauseSyntax::HigherThan(relation) => {
                                (relation.group_names(), true)
                            }
                            PrecedenceGroupClauseSyntax::LowerThan(relation) => {
                                (relation.group_names(), false)
                            }
                            PrecedenceGroupClauseSyntax::Associativity(_) => continue,
                        };
                        for name in names {
                            let Some(resolution) =
                                resolve_in_closure(group_resolution, closure, name.text())
                            else {
                                // The declaration's own closure diagnoses a
                                // missing target. Inheriting closures merely
                                // omit the unusable relation.
                                if closure == owner_closure {
                                    diagnostics.push(Diagnostic::new(
                                        Severity::Error,
                                        format!("unknown precedence group `{}`", name.text()),
                                        Label::new(
                                            name.span(),
                                            "no metadata provider declares this group",
                                        ),
                                    ));
                                    poisoned_groups.insert(shell.id.index());
                                }
                                continue;
                            };
                            let Resolution::Unique(target) = *resolution else {
                                // The duplicate provider bucket owns the root error.
                                continue;
                            };
                            if target == shell.id {
                                if closure == owner_closure {
                                    diagnostics.push(Diagnostic::new(
                                        Severity::Error,
                                        format!(
                                            "precedence group `{}` cannot relate to itself",
                                            shell.syntax.name().text()
                                        ),
                                        Label::new(name.span(), "this relation forms a self-edge"),
                                    ));
                                    poisoned_groups.insert(shell.id.index());
                                }
                                continue;
                            }
                            let edge = if source_is_higher {
                                (shell.id.index(), target.index())
                            } else {
                                (target.index(), shell.id.index())
                            };
                            normalized.insert(edge);
                            anchors.entry(edge).or_default().push(name.span());
                        }
                    }
                }

                ClosurePrecedenceEdges {
                    normalized,
                    anchors,
                }
            })
            .collect()
    }

    /// Excludes malformed incident edges, diagnoses cyclic components, and
    /// returns transitive reachability for the remaining graph.
    fn validate_precedence_cycles(
        &self,
        edges_by_closure: &[ClosurePrecedenceEdges],
        poisoned_groups: &mut HashSet<usize>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Vec<PrecedenceGraphValidation> {
        let root_poisoned_groups = poisoned_groups.clone();
        let mut cyclic_groups = HashSet::new();
        let mut diagnosed_components = HashSet::<Vec<usize>>::new();
        let mut graphs = Vec::with_capacity(edges_by_closure.len());

        for closure_edges in edges_by_closure {
            // A malformed declaration cannot create a derived cycle
            // diagnostic. Filtering every incident edge preserves independent
            // healthy components while keeping the root error local.
            let healthy_edges = closure_edges
                .normalized
                .iter()
                .copied()
                .filter(|(higher, lower)| {
                    !root_poisoned_groups.contains(higher) && !root_poisoned_groups.contains(lower)
                })
                .collect::<Vec<_>>();
            let graph =
                PrecedenceGraphValidation::analyze(self.precedence_groups.len(), healthy_edges);
            for component in graph.cyclic_components() {
                let mut members = component.clone();
                members.sort_by_key(|index| {
                    span_key(self.precedence_groups[*index].syntax.name().span())
                });
                if !diagnosed_components.insert(members.clone()) {
                    continue;
                }
                let first = members[0];
                let mut diagnostic = Diagnostic::new(
                    Severity::Error,
                    "precedence relationships form a cycle",
                    Label::new(
                        self.precedence_groups[first].syntax.name().span(),
                        "this group participates in a precedence cycle",
                    ),
                );
                for member in members.iter().copied().skip(1) {
                    diagnostic = diagnostic.with_secondary_label(Label::new(
                        self.precedence_groups[member].syntax.name().span(),
                        "this group is in the same cycle",
                    ));
                }
                let member_set = members.iter().copied().collect::<HashSet<_>>();
                let mut anchors = closure_edges
                    .anchors
                    .iter()
                    .filter(|((higher, lower), _)| {
                        member_set.contains(higher) && member_set.contains(lower)
                    })
                    .flat_map(|(_, anchors)| anchors.iter().copied())
                    .collect::<Vec<_>>();
                anchors.sort_by_key(|span| span_key(*span));
                anchors.dedup();
                for anchor in anchors {
                    diagnostic = diagnostic.with_secondary_label(Label::new(
                        anchor,
                        "this relationship contributes to the cycle",
                    ));
                }
                diagnostics.push(diagnostic);
                cyclic_groups.extend(component.iter().copied());
            }
            graphs.push(graph);
        }

        poisoned_groups.extend(cyclic_groups);

        graphs
    }

    /// Resolves every unique infix declaration to one healthy group identity.
    fn validate_operator_declarations(
        &self,
        module_closures: &ModuleProviderClosureStore,
        group_resolution: &ClosureResolutions<String, PrecedenceGroupID>,
        operator_resolution: &ClosureResolutions<OperatorKey, OperatorDeclarationID>,
        poisoned_groups: &HashSet<usize>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> OperatorValidation {
        let mut invalid_operators = HashSet::new();
        let mut operators = vec![None; self.operators.len()];
        for shell in &self.operators {
            let key = operator_key(shell.syntax);
            let owner_closure = module_closures
                .closure_for_module(shell.module)
                .expect("every operator shell belongs to an ordinary module")
                .id();
            if !matches!(
                resolve_in_closure(operator_resolution, owner_closure, &key),
                Some(Resolution::Unique(id)) if *id == shell.id
            ) {
                invalid_operators.insert(shell.id.index());
                continue;
            }
            let Some(group_resolution) = resolve_in_closure(
                group_resolution,
                owner_closure,
                shell.syntax.precedence_group_name().text(),
            )
            .copied() else {
                diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "unknown precedence group `{}`",
                        shell.syntax.precedence_group_name().text()
                    ),
                    Label::new(
                        shell.syntax.precedence_group_name().span(),
                        "this operator names a group with no metadata provider",
                    ),
                ));
                invalid_operators.insert(shell.id.index());
                continue;
            };
            let Resolution::Unique(group) = group_resolution else {
                invalid_operators.insert(shell.id.index());
                continue;
            };
            if poisoned_groups.contains(&group.index()) {
                invalid_operators.insert(shell.id.index());
                continue;
            }
            operators[shell.id.index()] = Some(OperatorDeclaration {
                id: shell.id,
                key,
                precedence_group: Some(group),
                declaration_span: shell.syntax.span(),
            });
        }

        OperatorValidation {
            operators,
            invalid_operator_indexes: invalid_operators,
        }
    }

    /// Validates callable shape and links each healthy shell to its exact key.
    fn validate_operator_callables(
        &self,
        module_closures: &ModuleProviderClosureStore,
        operator_resolution: &ClosureResolutions<OperatorKey, OperatorDeclarationID>,
        invalid_operators: &HashSet<usize>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Vec<Vec<OperatorCallable>> {
        let mut callables = vec![Vec::new(); self.operators.len()];
        for shell in &self.callables {
            let parameter_count = shell.source.signature.parameters().parameters().len();
            let valid_arity = parameter_count == 2;
            let key = callable_key(shell.source.signature);
            let owner_closure = module_closures
                .closure_for_module(shell.module)
                .expect("every operator callable belongs to an ordinary module")
                .id();
            let resolution = resolve_in_closure(operator_resolution, owner_closure, &key).copied();
            if resolution.is_none() {
                diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "unknown {} operator `{}`",
                        fixity_name(key.fixity()),
                        key.spelling()
                    ),
                    Label::new(
                        shell.source.signature.name().span(),
                        "declare metadata for this exact operator before implementing it",
                    ),
                ));
            }
            if !valid_arity {
                diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    "infix operator function must declare exactly two operands",
                    Label::new(
                        shell.source.signature.parameters().span(),
                        format!("this declaration has {parameter_count} explicit parameters"),
                    ),
                ));
            }
            let Some(resolution) = resolution else {
                continue;
            };
            let Resolution::Unique(operator) = resolution else {
                // The duplicate exact-key bucket owns the root diagnostic.
                continue;
            };
            if invalid_operators.contains(&operator.index()) {
                continue;
            }
            if !valid_arity {
                continue;
            }
            callables[operator.index()].push(OperatorCallable {
                operator,
                exposed_declaration: shell.source.exposed_declaration,
                callable_declaration: shell.source.callable_declaration,
                role: shell.source.role,
                declaration_span: shell.source.declaration_span,
                providers: canonical_provider_paths(&shell.providers),
            });
        }

        callables
    }

    /// Consumes validated shells and discards every remaining syntax borrow.
    fn into_store(
        self,
        provider_projections: Vec<OperatorProviderProjection>,
        group_resolution: ClosureResolutions<String, PrecedenceGroupID>,
        operator_resolution: ClosureResolutions<OperatorKey, OperatorDeclarationID>,
        precedence: PrecedenceValidation,
        operator_validation: OperatorValidation,
        callables: Vec<Vec<OperatorCallable>>,
    ) -> OperatorMetadataStore {
        let providers = self.providers;
        let precedence_groups = precedence
            .groups
            .into_iter()
            .map(|group| group.expect("successful validation resolves every group shell"))
            .collect();
        let operators = operator_validation
            .operators
            .into_iter()
            .map(|operator| operator.expect("successful validation resolves every operator shell"))
            .collect();
        let group_providers = self
            .precedence_groups
            .iter()
            .map(|shell| canonical_provider_paths(&shell.providers))
            .collect();
        let operator_providers = self
            .operators
            .iter()
            .map(|shell| canonical_provider_paths(&shell.providers))
            .collect();
        let callables_by_closure = provider_projections
            .iter()
            .map(|projection| {
                let visible = projection.providers.iter().copied().collect::<HashSet<_>>();
                callables
                    .iter()
                    .map(|operator_callables| {
                        operator_callables
                            .iter()
                            .filter(|callable| {
                                callable
                                    .providers
                                    .iter()
                                    .any(|provider| visible.contains(provider))
                            })
                            .cloned()
                            .collect::<Vec<_>>()
                            .into_boxed_slice()
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
        let groups_by_closure = group_resolution
            .into_iter()
            .map(|resolutions| {
                resolutions
                    .into_iter()
                    .map(|(name, resolution)| match resolution {
                        Resolution::Unique(group) => (name, group),
                        Resolution::Poisoned => {
                            unreachable!("successful metadata sealing has no poisoned group name")
                        }
                    })
                    .collect()
            })
            .collect();
        let operators_by_closure = operator_resolution
            .into_iter()
            .map(|resolutions| {
                resolutions
                    .into_iter()
                    .map(|(key, resolution)| match resolution {
                        Resolution::Unique(operator) => (key, operator),
                        Resolution::Poisoned => {
                            unreachable!("successful metadata sealing has no poisoned operator key")
                        }
                    })
                    .collect()
            })
            .collect();
        let precedence_reachability_by_closure = precedence
            .graphs
            .into_iter()
            .map(PrecedenceGraphValidation::into_reachability)
            .collect();

        OperatorMetadataStore::from_validated(ValidatedOperatorMetadata {
            program: self.program,
            providers,
            provider_projections,
            precedence_groups,
            precedence_group_providers: group_providers,
            operators,
            operator_providers,
            callables_by_closure,
            precedence_reachability_by_closure,
            groups_by_closure,
            operators_by_closure,
        })
    }

    /// Classifies exact group-name uniqueness in each shared provider closure.
    ///
    /// A declaration reached through several closures remains one identity.
    /// Duplicate diagnostics are therefore keyed by the exact source pair and
    /// emitted once even when several closures expose the same collision.
    fn classify_precedence_group_names(
        &self,
        provider_projections: &[OperatorProviderProjection],
        primary_module: ModuleID,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> ClosureResolutions<String, PrecedenceGroupID> {
        let mut diagnosed_pairs = HashSet::new();
        let mut resolutions = Vec::with_capacity(provider_projections.len());

        for projection in provider_projections {
            let visible = projection.providers.iter().copied().collect::<HashSet<_>>();
            let mut buckets = HashMap::<String, Vec<usize>>::new();
            for (index, shell) in self.precedence_groups.iter().enumerate() {
                if shell
                    .providers
                    .iter()
                    .any(|provider| visible.contains(provider))
                {
                    buckets
                        .entry(shell.syntax.name().text().to_owned())
                        .or_default()
                        .push(index);
                }
            }
            let mut buckets = buckets.into_iter().collect::<Vec<_>>();
            buckets.sort_by(|(left, _), (right, _)| left.cmp(right));
            let mut closure_resolutions = HashMap::new();
            for (name, mut indexes) in buckets {
                indexes.sort_by_key(|index| {
                    let shell = &self.precedence_groups[*index];
                    duplicate_diagnostic_key(
                        shell.module,
                        shell.syntax.name().span(),
                        primary_module,
                    )
                });
                if indexes.len() == 1 {
                    closure_resolutions.insert(
                        name,
                        Resolution::Unique(self.precedence_groups[indexes[0]].id),
                    );
                    continue;
                }
                let first = indexes[0];
                let first_span = self.precedence_groups[first].syntax.name().span();
                for duplicate in indexes.iter().copied().skip(1) {
                    if diagnosed_pairs.insert((first, duplicate)) {
                        diagnostics.push(
                            Diagnostic::new(
                                Severity::Error,
                                format!("duplicate precedence group `{name}`"),
                                Label::new(
                                    self.precedence_groups[duplicate].syntax.name().span(),
                                    "this provider closure already contains a distinct group with this name",
                                ),
                            )
                            .with_secondary_label(Label::new(first_span, "first provider is here")),
                        );
                    }
                }
                closure_resolutions.insert(name, Resolution::Poisoned);
            }
            resolutions.push(closure_resolutions);
        }

        resolutions
    }

    /// Classifies exact fixity-and-spelling uniqueness in each shared closure.
    fn classify_operator_keys(
        &self,
        provider_projections: &[OperatorProviderProjection],
        primary_module: ModuleID,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> ClosureResolutions<OperatorKey, OperatorDeclarationID> {
        let mut diagnosed_pairs = HashSet::new();
        let mut resolutions = Vec::with_capacity(provider_projections.len());

        for projection in provider_projections {
            let visible = projection.providers.iter().copied().collect::<HashSet<_>>();
            let mut buckets = HashMap::<OperatorKey, Vec<usize>>::new();
            for (index, shell) in self.operators.iter().enumerate() {
                if shell
                    .providers
                    .iter()
                    .any(|provider| visible.contains(provider))
                {
                    buckets
                        .entry(operator_key(shell.syntax))
                        .or_default()
                        .push(index);
                }
            }
            let mut buckets = buckets.into_iter().collect::<Vec<_>>();
            buckets.sort_by(|(left, _), (right, _)| {
                operator_key_sort_key(left).cmp(&operator_key_sort_key(right))
            });
            let mut closure_resolutions = HashMap::new();
            for (key, mut indexes) in buckets {
                indexes.sort_by_key(|index| {
                    let shell = &self.operators[*index];
                    duplicate_diagnostic_key(
                        shell.module,
                        shell.syntax.symbol().span(),
                        primary_module,
                    )
                });
                if indexes.len() == 1 {
                    closure_resolutions
                        .insert(key, Resolution::Unique(self.operators[indexes[0]].id));
                    continue;
                }
                let first = indexes[0];
                let first_span = self.operators[first].syntax.symbol().span();
                for duplicate in indexes.iter().copied().skip(1) {
                    if diagnosed_pairs.insert((first, duplicate)) {
                        diagnostics.push(
                            Diagnostic::new(
                                Severity::Error,
                                format!(
                                    "duplicate {} operator metadata `{}`",
                                    fixity_name(key.fixity()),
                                    key.spelling()
                                ),
                                Label::new(
                                    self.operators[duplicate].syntax.symbol().span(),
                                    "this provider closure already contains a distinct declaration for this exact key",
                                ),
                            )
                            .with_secondary_label(Label::new(first_span, "first provider is here")),
                        );
                    }
                }
                closure_resolutions.insert(key, Resolution::Poisoned);
            }
            resolutions.push(closure_resolutions);
        }

        resolutions
    }

    fn assert_provider(&self, provider: OperatorMetadataProviderID) {
        assert!(
            provider.belongs_to(self.program) && self.providers.get(provider.index()).is_some(),
            "operator metadata must be indexed through a registered same-program provider"
        );
    }
}

fn operator_key(syntax: &InfixOperatorDeclarationSyntax) -> OperatorKey {
    OperatorKey::new(OperatorFixity::Infix, syntax.symbol().text())
}

fn callable_key(signature: &FunctionSignatureSyntax) -> OperatorKey {
    let modifier = signature
        .fixity_modifier()
        .expect("operator callable syntax retains its fixity modifier");
    let fixity = match modifier.text() {
        "infix" => OperatorFixity::Infix,
        "prefix" => OperatorFixity::Prefix,
        "postfix" => OperatorFixity::Postfix,
        _ => unreachable!("the parser admits only contextual fixity modifiers"),
    };
    OperatorKey::new(fixity, signature.name().text())
}

fn fixity_name(fixity: OperatorFixity) -> &'static str {
    match fixity {
        OperatorFixity::Prefix => "prefix",
        OperatorFixity::Infix => "infix",
        OperatorFixity::Postfix => "postfix",
    }
}

fn operator_key_sort_key(key: &OperatorKey) -> (u8, &str) {
    let fixity = match key.fixity() {
        OperatorFixity::Prefix => 0,
        OperatorFixity::Infix => 1,
        OperatorFixity::Postfix => 2,
    };
    (fixity, key.spelling())
}

fn add_provider_path(
    providers: &mut Vec<OperatorMetadataProviderID>,
    provider: OperatorMetadataProviderID,
) {
    if !providers.contains(&provider) {
        providers.push(provider);
    }
}

fn canonical_provider_paths(
    providers: &[OperatorMetadataProviderID],
) -> Box<[OperatorMetadataProviderID]> {
    let mut providers = providers.to_vec();
    providers.sort_by_key(|provider| provider.index());
    providers.dedup();
    providers.into_boxed_slice()
}

/// Resolves one exact key in a classified shared provider closure.
fn resolve_in_closure<'a, Key, Query, Identity>(
    resolutions: &'a ClosureResolutions<Key, Identity>,
    closure: ModuleProviderClosureID,
    key: &Query,
) -> Option<&'a Resolution<Identity>>
where
    Key: Eq + std::hash::Hash + std::borrow::Borrow<Query>,
    Query: Eq + std::hash::Hash + ?Sized,
{
    resolutions
        .get(closure.index())
        .and_then(|visible| visible.get(key))
}

fn span_key(span: Span) -> (usize, usize, usize) {
    (
        span.source_id().index(),
        span.start().offset(),
        span.end().offset(),
    )
}

/// Orders duplicate labels without making provider order semantic.
///
/// A primary-source declaration is diagnosed as the conflicting declaration
/// when an imported dependency already supplies the same metadata. Physical
/// source order is only a deterministic presentation tie-breaker within the
/// dependency or primary partition; every multi-entry bucket remains poisoned.
fn duplicate_diagnostic_key(
    module: ModuleID,
    span: Span,
    primary_module: ModuleID,
) -> (bool, (usize, usize, usize)) {
    (module == primary_module, span_key(span))
}
