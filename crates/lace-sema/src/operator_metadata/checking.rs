//! Syntax-backed operator-metadata indexing, validation, and sealing.
//!
//! This module owns unfinished state. It allocates stable identities before
//! resolving any names, records every provider path to a syntax occurrence,
//! and consumes all CST borrows when it produces the immutable public store.

use std::collections::{BTreeSet, HashMap, HashSet};

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{
    FunctionSignatureSyntax, InfixOperatorDeclarationSyntax, OperatorFixity,
    PrecedenceAssociativitySyntax, PrecedenceGroupClauseSyntax, PrecedenceGroupDeclarationSyntax,
};

use crate::modules::SemanticModuleLayout;
use crate::{
    DeclRef, ModuleID, OperatorDeclarationID, OperatorMetadataClosureID,
    OperatorMetadataProviderID, PrecedenceGroupID, SemanticProgramID,
};

use super::precedence_graph::PrecedenceGraphValidation;
use super::{
    OperatorCallable, OperatorCallableRole, OperatorDeclaration, OperatorKey,
    OperatorMetadataClosure, OperatorMetadataProvider, OperatorMetadataProviderSource,
    OperatorMetadataStore, PrecedenceAssociativity, PrecedenceGroup, ValidatedOperatorMetadata,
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
type ModuleResolutions<Key, Identity> = HashMap<ModuleID, HashMap<Key, Resolution<Identity>>>;

/// Validated group records plus the graph facts needed by operator sealing.
struct PrecedenceValidation {
    groups: Vec<Option<PrecedenceGroup>>,
    poisoned_group_indexes: HashSet<usize>,
    graph: PrecedenceGraphValidation,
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

    /// Validates every module-local base closure and discards syntax borrows.
    ///
    /// Invalid metadata returns all independent root diagnostics. No partially
    /// sealed store is published, although validation continues internally to
    /// find unrelated declaration errors in the same source.
    pub(crate) fn seal(
        self,
        modules: &SemanticModuleLayout,
    ) -> Result<OperatorMetadataStore, Vec<Diagnostic>> {
        let mut diagnostics = Vec::new();
        let group_resolution =
            self.classify_precedence_group_names(modules.prelude, &mut diagnostics);
        let precedence =
            self.validate_precedence(&group_resolution, modules.prelude, &mut diagnostics);
        let operator_resolution = self.classify_operator_keys(modules.prelude, &mut diagnostics);
        let operator_validation = self.validate_operator_declarations(
            &group_resolution,
            &operator_resolution,
            modules.prelude,
            &precedence.poisoned_group_indexes,
            &mut diagnostics,
        );
        let callables = self.validate_operator_callables(
            &operator_resolution,
            modules.prelude,
            &operator_validation.invalid_operator_indexes,
            &mut diagnostics,
        );

        if !diagnostics.is_empty() {
            return Err(diagnostics);
        }

        Ok(self.into_store(
            modules,
            precedence.groups,
            operator_validation.operators,
            callables,
            precedence.graph,
        ))
    }

    fn provider_module(&self, provider: OperatorMetadataProviderID) -> ModuleID {
        self.providers[provider.index()].source.module()
    }

    /// Checks associativity, directed relations, and cycles in dependency order.
    fn validate_precedence(
        &self,
        group_resolution: &ModuleResolutions<String, PrecedenceGroupID>,
        prelude: Option<ModuleID>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> PrecedenceValidation {
        let mut poisoned_groups = HashSet::new();
        let groups = self.validate_associativity(
            group_resolution,
            prelude,
            &mut poisoned_groups,
            diagnostics,
        );
        let (normalized_edges, edge_anchors) = self.collect_precedence_edges(
            group_resolution,
            prelude,
            &mut poisoned_groups,
            diagnostics,
        );
        let graph = self.validate_precedence_cycles(
            &normalized_edges,
            &edge_anchors,
            &mut poisoned_groups,
            diagnostics,
        );

        PrecedenceValidation {
            groups,
            poisoned_group_indexes: poisoned_groups,
            graph,
        }
    }

    /// Normalizes each unique group's optional associativity declaration.
    fn validate_associativity(
        &self,
        group_resolution: &ModuleResolutions<String, PrecedenceGroupID>,
        prelude: Option<ModuleID>,
        poisoned_groups: &mut HashSet<usize>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Vec<Option<PrecedenceGroup>> {
        let mut groups = vec![None; self.precedence_groups.len()];

        for shell in &self.precedence_groups {
            if !matches!(
                resolve_in_base_closure(
                    group_resolution,
                    prelude,
                    shell.module,
                    shell.syntax.name().text(),
                ),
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

    /// Resolves and normalizes written relations to unique higher-to-lower edges.
    ///
    /// Written anchors remain separate from the edge set so repeated and
    /// inverse-spelled relations are semantically idempotent without losing the
    /// source locations needed to explain a later cycle.
    fn collect_precedence_edges(
        &self,
        group_resolution: &ModuleResolutions<String, PrecedenceGroupID>,
        prelude: Option<ModuleID>,
        poisoned_groups: &mut HashSet<usize>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> (BTreeSet<PrecedenceEdge>, HashMap<PrecedenceEdge, Vec<Span>>) {
        let mut normalized_edges = BTreeSet::new();
        let mut edge_anchors = HashMap::<PrecedenceEdge, Vec<Span>>::new();

        for shell in &self.precedence_groups {
            if !matches!(
                resolve_in_base_closure(
                    group_resolution,
                    prelude,
                    shell.module,
                    shell.syntax.name().text(),
                ),
                Some(Resolution::Unique(id)) if *id == shell.id
            ) {
                continue;
            }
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
                    let Some(resolution) = resolve_in_base_closure(
                        group_resolution,
                        prelude,
                        shell.module,
                        name.text(),
                    ) else {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            format!("unknown precedence group `{}`", name.text()),
                            Label::new(name.span(), "no metadata provider declares this group"),
                        ));
                        poisoned_groups.insert(shell.id.index());
                        continue;
                    };
                    let Resolution::Unique(target) = *resolution else {
                        // The duplicate provider bucket owns the root error.
                        continue;
                    };
                    if target == shell.id {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            format!(
                                "precedence group `{}` cannot relate to itself",
                                shell.syntax.name().text()
                            ),
                            Label::new(name.span(), "this relation forms a self-edge"),
                        ));
                        poisoned_groups.insert(shell.id.index());
                        continue;
                    }
                    let edge = if source_is_higher {
                        (shell.id.index(), target.index())
                    } else {
                        (target.index(), shell.id.index())
                    };
                    normalized_edges.insert(edge);
                    edge_anchors.entry(edge).or_default().push(name.span());
                }
            }
        }

        (normalized_edges, edge_anchors)
    }

    /// Excludes malformed incident edges, diagnoses cyclic components, and
    /// returns transitive reachability for the remaining graph.
    fn validate_precedence_cycles(
        &self,
        normalized_edges: &BTreeSet<PrecedenceEdge>,
        edge_anchors: &HashMap<PrecedenceEdge, Vec<Span>>,
        poisoned_groups: &mut HashSet<usize>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> PrecedenceGraphValidation {
        // A malformed declaration cannot create a derived cycle diagnostic.
        // Filtering every incident edge preserves independent healthy
        // components while keeping the malformed declaration's root error local.
        let healthy_edges = normalized_edges
            .iter()
            .copied()
            .filter(|(higher, lower)| {
                !poisoned_groups.contains(higher) && !poisoned_groups.contains(lower)
            })
            .collect::<Vec<_>>();
        let graph = PrecedenceGraphValidation::analyze(self.precedence_groups.len(), healthy_edges);
        for component in graph.cyclic_components() {
            let mut members = component.clone();
            members
                .sort_by_key(|index| span_key(self.precedence_groups[*index].syntax.name().span()));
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
            let mut anchors = edge_anchors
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
            poisoned_groups.extend(component.iter().copied());
        }

        graph
    }

    /// Resolves every unique infix declaration to one healthy group identity.
    fn validate_operator_declarations(
        &self,
        group_resolution: &ModuleResolutions<String, PrecedenceGroupID>,
        operator_resolution: &ModuleResolutions<OperatorKey, OperatorDeclarationID>,
        prelude: Option<ModuleID>,
        poisoned_groups: &HashSet<usize>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> OperatorValidation {
        let mut invalid_operators = HashSet::new();
        let mut operators = vec![None; self.operators.len()];
        for shell in &self.operators {
            let key = operator_key(shell.syntax);
            if !matches!(
                resolve_in_base_closure(operator_resolution, prelude, shell.module, &key),
                Some(Resolution::Unique(id)) if *id == shell.id
            ) {
                invalid_operators.insert(shell.id.index());
                continue;
            }
            let Some(group_resolution) = resolve_in_base_closure(
                group_resolution,
                prelude,
                shell.module,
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
        operator_resolution: &ModuleResolutions<OperatorKey, OperatorDeclarationID>,
        prelude: Option<ModuleID>,
        invalid_operators: &HashSet<usize>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Vec<Vec<OperatorCallable>> {
        let mut callables = vec![Vec::new(); self.operators.len()];
        for shell in &self.callables {
            let parameter_count = shell.source.signature.parameters().parameters().len();
            let valid_arity = parameter_count == 2;
            let key = callable_key(shell.source.signature);
            let resolution =
                resolve_in_base_closure(operator_resolution, prelude, shell.module, &key).copied();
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
        modules: &SemanticModuleLayout,
        precedence_groups: Vec<Option<PrecedenceGroup>>,
        operators: Vec<Option<OperatorDeclaration>>,
        callables: Vec<Vec<OperatorCallable>>,
        graph: PrecedenceGraphValidation,
    ) -> OperatorMetadataStore {
        let providers = self.providers;
        let prelude_providers = modules.prelude.map_or_else(Vec::new, |prelude| {
            providers
                .iter()
                .filter(|provider| provider.source.module() == prelude)
                .map(|provider| provider.id)
                .collect()
        });
        let closure_modules = modules
            .prelude
            .into_iter()
            .chain(modules.environment.iter().map(|(_, module)| *module))
            .chain(std::iter::once(modules.primary))
            .collect::<Vec<_>>();
        let mut closures = Vec::with_capacity(closure_modules.len());
        let mut module_closures = HashMap::new();
        for module in closure_modules {
            let mut visible = prelude_providers.clone();
            if Some(module) != modules.prelude {
                visible.extend(
                    providers
                        .iter()
                        .filter(|provider| provider.source.module() == module)
                        .map(|provider| provider.id),
                );
            }
            visible.sort_by_key(|provider| provider.index());
            visible.dedup();
            let id = OperatorMetadataClosureID::new(self.program, closures.len());
            closures.push(OperatorMetadataClosure {
                id,
                providers: visible.into_boxed_slice(),
            });
            module_closures.insert(module, id);
        }
        let primary_closure = *module_closures
            .get(&modules.primary)
            .expect("the primary module always receives a metadata closure");
        let precedence_groups = precedence_groups
            .into_iter()
            .map(|group| group.expect("successful validation resolves every group shell"))
            .collect();
        let operators = operators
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
        let callables = callables
            .into_iter()
            .map(|callables| callables.into_boxed_slice())
            .collect();

        OperatorMetadataStore::from_validated(ValidatedOperatorMetadata {
            program: self.program,
            providers,
            closures,
            primary_closure,
            module_closures,
            precedence_groups,
            precedence_group_providers: group_providers,
            operators,
            operator_providers,
            callables,
            reachability: graph.into_reachability(),
        })
    }

    /// Classifies exact group-name uniqueness in each module's base closure.
    fn classify_precedence_group_names(
        &self,
        prelude: Option<ModuleID>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> ModuleResolutions<String, PrecedenceGroupID> {
        let mut buckets = HashMap::<(ModuleID, String), Vec<usize>>::new();
        for (index, shell) in self.precedence_groups.iter().enumerate() {
            buckets
                .entry((shell.module, shell.syntax.name().text().to_owned()))
                .or_default()
                .push(index);
        }

        let mut buckets = buckets.into_iter().collect::<Vec<_>>();
        buckets.sort_by(
            |((left_module, left_name), _), ((right_module, right_name), _)| {
                left_module
                    .index()
                    .cmp(&right_module.index())
                    .then_with(|| left_name.cmp(right_name))
            },
        );
        let mut resolutions = ModuleResolutions::new();
        for ((module, name), mut indexes) in buckets {
            indexes
                .sort_by_key(|index| span_key(self.precedence_groups[*index].syntax.name().span()));
            if indexes.len() == 1 {
                resolutions.entry(module).or_default().insert(
                    name,
                    Resolution::Unique(self.precedence_groups[indexes[0]].id),
                );
                continue;
            }
            let first_span = self.precedence_groups[indexes[0]].syntax.name().span();
            for duplicate in indexes.iter().copied().skip(1) {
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
            resolutions
                .entry(module)
                .or_default()
                .insert(name, Resolution::Poisoned);
        }
        self.poison_group_collisions_with_prelude(&mut resolutions, prelude, diagnostics);
        resolutions
    }

    /// Classifies exact fixity-and-spelling uniqueness in each base closure.
    fn classify_operator_keys(
        &self,
        prelude: Option<ModuleID>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> ModuleResolutions<OperatorKey, OperatorDeclarationID> {
        let mut buckets = HashMap::<(ModuleID, OperatorKey), Vec<usize>>::new();
        for (index, shell) in self.operators.iter().enumerate() {
            buckets
                .entry((shell.module, operator_key(shell.syntax)))
                .or_default()
                .push(index);
        }
        let mut buckets = buckets.into_iter().collect::<Vec<_>>();
        buckets.sort_by(|((left_module, left), _), ((right_module, right), _)| {
            left_module
                .index()
                .cmp(&right_module.index())
                .then_with(|| operator_key_sort_key(left).cmp(&operator_key_sort_key(right)))
        });

        let mut resolutions = ModuleResolutions::new();
        for ((module, key), mut indexes) in buckets {
            indexes.sort_by_key(|index| span_key(self.operators[*index].syntax.symbol().span()));
            if indexes.len() == 1 {
                resolutions
                    .entry(module)
                    .or_default()
                    .insert(key, Resolution::Unique(self.operators[indexes[0]].id));
                continue;
            }
            let first_span = self.operators[indexes[0]].syntax.symbol().span();
            for duplicate in indexes.iter().copied().skip(1) {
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
            resolutions
                .entry(module)
                .or_default()
                .insert(key, Resolution::Poisoned);
        }
        self.poison_operator_collisions_with_prelude(&mut resolutions, prelude, diagnostics);
        resolutions
    }

    /// Diagnoses local metadata that collides with inherited prelude groups.
    ///
    /// Classification first establishes unique module-local candidates. This
    /// phase snapshots collision coordinates, sorts them by stable semantic and
    /// source keys, emits diagnostics in that order, and only then poisons each
    /// resolution. Separating discovery from mutation avoids `HashMap` order
    /// leaking into diagnostics while preserving inherited-provider semantics.
    fn poison_group_collisions_with_prelude(
        &self,
        resolutions: &mut ModuleResolutions<String, PrecedenceGroupID>,
        prelude: Option<ModuleID>,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let Some(prelude) = prelude else { return };
        let Some(prelude_resolutions) = resolutions.get(&prelude).cloned() else {
            return;
        };
        let mut collisions = resolutions
            .iter()
            .filter(|(module, _)| **module != prelude)
            .flat_map(|(module, local)| {
                local
                    .iter()
                    .filter(|(name, resolution)| {
                        matches!(resolution, Resolution::Unique(_))
                            && prelude_resolutions.contains_key(*name)
                    })
                    .map(|(name, _)| (*module, name.clone()))
            })
            .collect::<Vec<_>>();
        collisions.sort_by(|(left_module, left_name), (right_module, right_name)| {
            left_module
                .index()
                .cmp(&right_module.index())
                .then_with(|| left_name.cmp(right_name))
                .then_with(|| {
                    let left = self
                        .precedence_groups
                        .iter()
                        .find(|shell| {
                            shell.module == *left_module && shell.syntax.name().text() == left_name
                        })
                        .expect("a classified group retains its declaration shell");
                    let right = self
                        .precedence_groups
                        .iter()
                        .find(|shell| {
                            shell.module == *right_module
                                && shell.syntax.name().text() == right_name
                        })
                        .expect("a classified group retains its declaration shell");
                    span_key(left.syntax.name().span()).cmp(&span_key(right.syntax.name().span()))
                })
        });

        for (module, name) in collisions {
            let local_shell = self
                .precedence_groups
                .iter()
                .find(|shell| shell.module == module && shell.syntax.name().text() == name)
                .expect("a unique module resolution retains its declaration shell");
            let prelude_shell = self
                .precedence_groups
                .iter()
                .find(|shell| shell.module == prelude && shell.syntax.name().text() == name)
                .expect("a prelude resolution retains its declaration shell");
            diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!("duplicate precedence group `{name}`"),
                    Label::new(
                        local_shell.syntax.name().span(),
                        "this module's base closure already contains the prelude group",
                    ),
                )
                .with_secondary_label(Label::new(
                    prelude_shell.syntax.name().span(),
                    "prelude provider is here",
                )),
            );
            *resolutions
                .get_mut(&module)
                .and_then(|local| local.get_mut(&name))
                .expect("a classified collision retains its resolution") = Resolution::Poisoned;
        }
    }

    /// Diagnoses local metadata that collides with inherited prelude operators.
    ///
    /// As with group collisions, collect and stably order exact coordinates
    /// before mutating the classified resolution tables. A collision is local
    /// versus inherited prelude metadata; unrelated sibling modules remain
    /// independent base closures.
    fn poison_operator_collisions_with_prelude(
        &self,
        resolutions: &mut ModuleResolutions<OperatorKey, OperatorDeclarationID>,
        prelude: Option<ModuleID>,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let Some(prelude) = prelude else { return };
        let Some(prelude_resolutions) = resolutions.get(&prelude).cloned() else {
            return;
        };
        let mut collisions = resolutions
            .iter()
            .filter(|(module, _)| **module != prelude)
            .flat_map(|(module, local)| {
                local
                    .iter()
                    .filter(|(key, resolution)| {
                        matches!(resolution, Resolution::Unique(_))
                            && prelude_resolutions.contains_key(*key)
                    })
                    .map(|(key, _)| (*module, key.clone()))
            })
            .collect::<Vec<_>>();
        collisions.sort_by(|(left_module, left_key), (right_module, right_key)| {
            left_module
                .index()
                .cmp(&right_module.index())
                .then_with(|| {
                    operator_key_sort_key(left_key).cmp(&operator_key_sort_key(right_key))
                })
                .then_with(|| {
                    let left = self
                        .operators
                        .iter()
                        .find(|shell| {
                            shell.module == *left_module && operator_key(shell.syntax) == *left_key
                        })
                        .expect("a classified operator retains its declaration shell");
                    let right = self
                        .operators
                        .iter()
                        .find(|shell| {
                            shell.module == *right_module
                                && operator_key(shell.syntax) == *right_key
                        })
                        .expect("a classified operator retains its declaration shell");
                    span_key(left.syntax.symbol().span())
                        .cmp(&span_key(right.syntax.symbol().span()))
                })
        });

        for (module, key) in collisions {
            let local_shell = self
                .operators
                .iter()
                .find(|shell| shell.module == module && operator_key(shell.syntax) == key)
                .expect("a unique module resolution retains its operator shell");
            let prelude_shell = self
                .operators
                .iter()
                .find(|shell| shell.module == prelude && operator_key(shell.syntax) == key)
                .expect("a prelude resolution retains its operator shell");
            diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "duplicate {} operator metadata `{}`",
                        fixity_name(key.fixity()),
                        key.spelling(),
                    ),
                    Label::new(
                        local_shell.syntax.symbol().span(),
                        "this module's base closure already contains the prelude operator",
                    ),
                )
                .with_secondary_label(Label::new(
                    prelude_shell.syntax.symbol().span(),
                    "prelude provider is here",
                )),
            );
            *resolutions
                .get_mut(&module)
                .and_then(|local| local.get_mut(&key))
                .expect("a classified collision retains its resolution") = Resolution::Poisoned;
        }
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

/// Resolves one exact key in a module's owner-plus-prelude base closure.
fn resolve_in_base_closure<'a, Key, Query, Identity>(
    resolutions: &'a ModuleResolutions<Key, Identity>,
    prelude: Option<ModuleID>,
    module: ModuleID,
    key: &Query,
) -> Option<&'a Resolution<Identity>>
where
    Key: Eq + std::hash::Hash + std::borrow::Borrow<Query>,
    Query: Eq + std::hash::Hash + ?Sized,
{
    resolutions
        .get(&module)
        .and_then(|local| local.get(key))
        .or_else(|| {
            (Some(module) != prelude)
                .then(|| prelude.and_then(|prelude| resolutions.get(&prelude)))
                .flatten()
                .and_then(|prelude| prelude.get(key))
        })
}

fn span_key(span: Span) -> (usize, usize, usize) {
    (
        span.source_id().index(),
        span.start().offset(),
        span.end().offset(),
    )
}
