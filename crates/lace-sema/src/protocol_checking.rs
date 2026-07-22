//! Derives demand-driven semantic contracts for interfaces and implementations.

// # Parametric Interface and Conformance Knowledge
//
// An interface denotes a family of callable contracts parameterized by its
// implicit subject, `This`, and by any parameters written in source. A
// conformance implementation supplies one member for each contract after that
// family has been specialized to the implementation's target type. This module
// turns the stable identities created during declaration indexing into immutable
// semantic facts for those two operations.
//
// ## Challenges
//
// Four constraints make this more than a direct traversal of the declarations:
//
// - Interface bodies are checked once under rigid parameters, but a conformance
//   needs contracts specialized through one exact proposition. Requirement-local
//   generic parameters must remain rigid and distinct during that specialization.
// - A member signature needs its enclosing implementation's target type to give
//   contextual meaning to `this`, while conformance matching needs the member
//   signature. Treating the complete implementation as one fact would therefore
//   create a dependency cycle.
// - A failed or cyclic query must poison facts derived from it without causing
//   each consumer to emit another diagnostic for the same root failure.
// - Requirement selection has two lexical sources but deliberately no overload
//   ranking or implicit coercion: an implementation is evidence only when its
//   canonical callable contract exactly matches the requirement.
//
// ## Approach
//
// The semantic database records four progressively more contextual fact layers.
// A `ProtocolSignature` checks an interface once under a complete rigid
// telescope. A `SpecializedProtocolSignature` substitutes one proposition into
// that signature without rechecking source. An `ImplementationSignature` checks
// only the implementation header, which gives members enough context without
// depending on them. Finally, a `ConformanceTemplate` pairs specialized
// requirements with declarations selected only by their callable signatures.
// Bodies remain a later fact. This ordering makes the dependency from headers
// to member signatures to requirement maps explicit, while poison flows in the
// same direction as ordinary knowledge.

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_syntax::ExpressionSyntax;

use crate::semantic_database::SemanticQueryEvaluation;
use crate::specialization::{
    prepare_generic_specialization_with_known_argument_types,
    prepare_generic_specialization_with_signature,
};
use crate::{
    ActiveInferenceRoot, CallableContract, CallableParameterSignature, CallableSignature,
    CheckedTypeTerm, CompileTimeNormalizer, CompileTimeTerm, DeclContentKind, DeclRef,
    FunctionBodyEnvironment, GenericParameterSignature, GenericSignature, ImplementationKind,
    InferenceRootBoundary, NameLookup, OverloadCandidateValidation, ProtocolConstructorID,
    ProtocolPropositionID, RequirementImplementation, RigidGenericEnvironment, SemanticChecker,
    SemanticFact, SemanticQuery, SpecializationArgument,
};

// ## Semantic Fact Vocabulary
//
// The fact types preserve the same distinctions as the derivation above. In
// particular, a protocol constructor is not confused with one application of
// that constructor, and an implementation header is useful before its body has
// proved every requirement.

// ### Parametric Protocol Contracts

/// One interface checked parametrically under its complete rigid telescope.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolSignature {
    constructor: ProtocolConstructorID,
    declaration: DeclRef,
    parameters: Vec<GenericParameterSignature>,
    requirements: Vec<ProtocolRequirementSignature>,
    poisoned: bool,
}

impl ProtocolSignature {
    pub(crate) fn new(
        constructor: ProtocolConstructorID,
        declaration: DeclRef,
        parameters: Vec<GenericParameterSignature>,
        requirements: Vec<ProtocolRequirementSignature>,
        poisoned: bool,
    ) -> Self {
        Self {
            constructor,
            declaration,
            parameters,
            requirements,
            poisoned,
        }
    }

    fn poisoned(constructor: ProtocolConstructorID, declaration: DeclRef) -> Self {
        Self {
            constructor,
            declaration,
            parameters: Vec::new(),
            requirements: Vec::new(),
            poisoned: true,
        }
    }

    /// Returns the nominal constructor whose contract was checked.
    pub fn constructor(&self) -> ProtocolConstructorID {
        self.constructor
    }

    /// Returns the outer generic declaration that introduces the interface.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the complete rigid telescope, including leading `This`.
    pub fn parameters(&self) -> &[GenericParameterSignature] {
        &self.parameters
    }

    /// Returns callable requirements in interface declaration order.
    pub fn requirements(&self) -> &[ProtocolRequirementSignature] {
        &self.requirements
    }

    pub(crate) fn contains_error(&self) -> bool {
        self.poisoned
            || self
                .parameters
                .iter()
                .any(|parameter| parameter.declared_type().contains_error())
            || self
                .requirements
                .iter()
                .any(ProtocolRequirementSignature::contains_error)
    }
}

/// One callable requirement within a checked protocol signature.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolRequirementSignature {
    ordinal: usize,
    contract: CallableContract,
}

impl ProtocolRequirementSignature {
    pub(crate) fn new(ordinal: usize, contract: CallableContract) -> Self {
        Self { ordinal, contract }
    }

    /// Returns the requirement's zero-based source position.
    pub fn ordinal(&self) -> usize {
        self.ordinal
    }

    /// Returns the canonical callable contract checked for this requirement.
    pub fn contract(&self) -> &CallableContract {
        &self.contract
    }

    pub(crate) fn contains_error(&self) -> bool {
        self.contract.contains_error()
    }
}

// ### Specialized Protocol Contracts

/// A protocol signature instantiated through one canonical proposition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SpecializedProtocolSignature {
    proposition: ProtocolPropositionID,
    declaration: DeclRef,
    requirements: Vec<ProtocolRequirementSignature>,
    poisoned: bool,
}

impl SpecializedProtocolSignature {
    pub(crate) fn new(
        proposition: ProtocolPropositionID,
        declaration: DeclRef,
        requirements: Vec<ProtocolRequirementSignature>,
        poisoned: bool,
    ) -> Self {
        Self {
            proposition,
            declaration,
            requirements,
            poisoned,
        }
    }

    /// Returns the proposition supplying the complete interface arguments.
    pub fn proposition(&self) -> ProtocolPropositionID {
        self.proposition
    }

    /// Returns protocol content selected under the proposition environment.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns specialized requirements in constructor declaration order.
    pub fn requirements(&self) -> &[ProtocolRequirementSignature] {
        &self.requirements
    }

    pub(crate) fn contains_error(&self) -> bool {
        self.poisoned
            || self
                .requirements
                .iter()
                .any(ProtocolRequirementSignature::contains_error)
    }
}

// ### Implementation Headers

/// Header knowledge shared by plain and conformance implementations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImplementationSignature {
    declaration: DeclRef,
    implementation: DeclRef,
    parameters: Vec<GenericParameterSignature>,
    target_type: CheckedTypeTerm,
    kind: ImplementationKind,
    proposition: Option<ProtocolPropositionID>,
    poisoned: bool,
}

impl ImplementationSignature {
    pub(crate) fn new(
        declaration: DeclRef,
        implementation: DeclRef,
        parameters: Vec<GenericParameterSignature>,
        target_type: CheckedTypeTerm,
        kind: ImplementationKind,
        proposition: Option<ProtocolPropositionID>,
        poisoned: bool,
    ) -> Self {
        Self {
            declaration,
            implementation,
            parameters,
            target_type,
            kind,
            proposition,
            poisoned,
        }
    }

    /// Returns the declaration exposed by the implementation binding.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the concrete implementation content under the same context.
    pub fn implementation(&self) -> DeclRef {
        self.implementation
    }

    /// Returns every rigid parameter visible in the implementation header.
    pub fn parameters(&self) -> &[GenericParameterSignature] {
        &self.parameters
    }

    /// Returns the checked type whose namespace the body extends.
    pub fn target_type(&self) -> CheckedTypeTerm {
        self.target_type
    }

    /// Returns whether this is a plain or conformance implementation.
    pub fn kind(&self) -> ImplementationKind {
        self.kind
    }

    /// Returns the conformance proposition, if the header checked successfully.
    pub fn proposition(&self) -> Option<ProtocolPropositionID> {
        self.proposition
    }

    pub(crate) fn contains_error(&self) -> bool {
        self.poisoned
            || self.target_type.contains_error()
            || self
                .parameters
                .iter()
                .any(|parameter| parameter.declared_type().contains_error())
            || (self.kind == ImplementationKind::Conformance && self.proposition.is_none())
    }
}

// ### Parametric Requirement Maps

/// A signature-checked map from requirements to satisfying declarations.
///
/// The proposition may still contain rigid implementation parameters, so this
/// map is a reusable conformance shape rather than evidence for one concrete
/// goal. Its mapped declarations have exact callable contracts, but their
/// bodies remain independent semantic facts checked after declaration-wide
/// validation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConformanceTemplate {
    declaration: DeclRef,
    proposition: ProtocolPropositionID,
    requirement_implementations: Vec<ConformanceTemplateMapping>,
}

impl ConformanceTemplate {
    pub(crate) fn new(
        declaration: DeclRef,
        proposition: ProtocolPropositionID,
        requirement_implementations: Vec<ConformanceTemplateMapping>,
    ) -> Self {
        Self {
            declaration,
            proposition,
            requirement_implementations,
        }
    }

    /// Returns the implementation declaration that owns this template.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the possibly rigid proposition pattern proved by the template.
    pub fn proposition(&self) -> ProtocolPropositionID {
        self.proposition
    }

    /// Returns mappings in protocol requirement order.
    pub fn requirement_implementations(&self) -> &[ConformanceTemplateMapping] {
        &self.requirement_implementations
    }
}

/// One requirement-to-declaration entry in a parametric conformance template.
///
/// The enclosed [`RequirementImplementation`] records the same semantic pair that a concrete witness will eventually retain.
/// Provenance belongs only to the template: it determines whether generic witness materialization applies the selected implementation frame or preserves the declaration's original lexical environment.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ConformanceTemplateMapping {
    requirement_implementation: RequirementImplementation,
    provenance: RequirementImplementationProvenance,
}

impl ConformanceTemplateMapping {
    pub(crate) fn new(
        requirement: DeclRef,
        implementation: DeclRef,
        provenance: RequirementImplementationProvenance,
    ) -> Self {
        Self {
            requirement_implementation: RequirementImplementation::new(requirement, implementation),
            provenance,
        }
    }

    /// Returns the specialized protocol requirement being satisfied.
    pub fn requirement(self) -> DeclRef {
        self.requirement_implementation.requirement()
    }

    /// Returns the declaration selected to satisfy the requirement.
    pub fn implementation(self) -> DeclRef {
        self.requirement_implementation.implementation()
    }

    /// Returns how the satisfying declaration acquired its template context.
    pub fn provenance(self) -> RequirementImplementationProvenance {
        self.provenance
    }
}

/// How a conformance template selected one requirement implementation.
///
/// This distinction does not affect whether the callable contract is exact; it records which declaration environment must be used later when the enclosing conformance implementation is specialized into a concrete witness.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RequirementImplementationProvenance {
    /// The satisfying declaration is owned directly by the implementation body and therefore inherits the implementation's selected generic frame.
    DirectMember,
    /// The satisfying declaration came from ordinary lookup outside the body and retains the substitution environment already present on its `DeclRef`.
    LexicalFallback,
}

#[derive(Clone, Copy)]
struct SelectedRequirementImplementation {
    declaration: DeclRef,
    provenance: RequirementImplementationProvenance,
}

/// Healthy callable contracts found at one requirement-selection tier.
///
/// Poisoned declarations are deliberately remembered but excluded from exact
/// comparison. Their own signature query already owns the root diagnostic;
/// retaining the bit prevents requirement matching from misreporting the
/// resulting lack of usable evidence as an independent mismatch.
struct RequirementCandidates {
    contracts: Vec<(DeclRef, CallableContract)>,
    encountered_poison: bool,
}

impl<'syntax> SemanticChecker<'syntax> {
    // ## Parametric Protocol Checking
    //
    // Protocol checking establishes the reusable contract for a constructor.
    // The implicit subject heads the rigid telescope, followed by all written
    // parameters; requirements are then checked under that complete environment
    // regardless of their source order. The query rejects recursive semantic
    // dependencies because no partial protocol fact is sound to expose.

    /// Demands one interface contract without specializing its rigid binders.
    pub(super) fn query_protocol_signature(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        constructor: ProtocolConstructorID,
    ) -> ProtocolSignature {
        let query = SemanticQuery::ProtocolSignature(constructor);
        let query_span = self.declaration_query_span(query);

        match self.semantic_database.begin(query) {
            SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::ProtocolSignature(signature) = *fact else {
                    panic!("a protocol-signature query must cache a protocol signature");
                };
                signature
            }
            SemanticQueryEvaluation::Start => {
                let root = self
                    .solver
                    .begin_inference_root(
                        &self.types,
                        parent_root,
                        InferenceRootBoundary::Declaration(
                            query_span.expect("a protocol query retains an interface span"),
                        ),
                    )
                    .expect("a cold protocol-signature query begins one declaration root");
                let signature = self.compute_protocol_signature(&root, constructor);
                let signature = self.finish_declaration_inference(root, query_span, signature);
                self.semantic_database
                    .finish(query, SemanticFact::ProtocolSignature(signature.clone()));
                signature
            }
            SemanticQueryEvaluation::Cycle(cycle) => {
                self.recover_protocol_signature_cycle(constructor, cycle.path())
            }
        }
    }

    fn compute_protocol_signature(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        constructor: ProtocolConstructorID,
    ) -> ProtocolSignature {
        // Indexing has already assigned separate identities to the surface
        // constructor, its generic content, the synthesized `This` binding, and
        // every requirement. Recover those identities before introducing any
        // semantic terms so that all terms share the constructor's substitution
        // context.
        let indexed = self
            .indexed_interfaces
            .iter()
            .find(|indexed| indexed.constructor == constructor)
            .cloned()
            .expect("protocol-signature queries target indexed interfaces");
        let declaration = self
            .declarations
            .reference_to_content(indexed.generic_content);
        let outer = self.rigid_environment_for_owner(inference_root, indexed.owning_implementation);

        // `This` is the leading parameter because every written interface
        // parameter and requirement may depend on the subject. Giving it a
        // rigid type lets the interface body be checked parametrically rather
        // than against any one eventual conforming type.
        let this_content = self
            .declarations
            .binding(indexed.this_parameter)
            .expect("an indexed interface retains synthesized `This`")
            .outermost_content();
        let this_declaration = DeclRef::new(this_content, declaration.substitutions());
        let this_type = self
            .types
            .rigid_parameter_type(this_declaration, "This")
            .expect("synthesized interface identity belongs to the type owner");
        let this_parameter = GenericParameterSignature {
            binding: indexed.this_parameter,
            declaration: this_declaration,
            term: CompileTimeTerm::RigidParameter(this_declaration),
            declared_type: self.types.type_classifier(),
            type_term: Some(this_type),
        };

        // Written parameters form the remainder of the telescope. Checking them
        // under `outer + This`, and then extending once with the entire result,
        // ensures requirement checking sees one canonical environment.
        let written_syntax = indexed
            .syntax
            .generic_parameters()
            .map(|clause| clause.parameters())
            .unwrap_or_default();
        let written_ambient = outer.extend(&[this_parameter], &[]);
        let written = self.check_written_generic_parameters(
            inference_root,
            crate::WrittenGenericTelescopeInput {
                generic_declaration: declaration,
                parameter_syntax: written_syntax,
                parameter_bindings: &indexed.written_parameters,
                ambient: &written_ambient,
                supports_requirements: false,
            },
        );
        let mut parameters = Vec::with_capacity(written.parameters.len() + 1);
        parameters.push(this_parameter);
        parameters.extend(written.parameters);
        let complete_environment = outer.extend(&parameters, &[]);

        // Constraints have semantic force, so an unchecked `where` clause must
        // poison this protocol fact instead of being silently discarded. The
        // query still checks the remaining surface to preserve useful local
        // diagnostics, while consumers refuse to derive evidence from the fact.
        let poisoned = if let Some(where_clause) = indexed.syntax.where_clause() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "interface `where` constraints are not checked yet",
                    Label::new(
                        where_clause.span(),
                        "constraint evidence is not represented in protocol signatures yet",
                    ),
                ),
            );
            true
        } else {
            false
        };

        // The indexed inventory is independent of semantic source order. Sort by
        // the declaration ordinal before checking so that stable diagnostic and
        // requirement-map order follows the interface as the programmer wrote it.
        // Every requirement receives the complete telescope and contextual
        // `This`; no requirement can accidentally depend on which sibling was
        // checked first.
        let mut requirements = self
            .indexed_requirements
            .iter()
            .copied()
            .filter(|requirement| requirement.protocol_content == indexed.protocol_content)
            .collect::<Vec<_>>();
        requirements.sort_by_key(|requirement| {
            let content = self
                .declarations
                .content(requirement.requirement_content)
                .expect("an indexed requirement should resolve");
            let DeclContentKind::FunctionRequirement(requirement) = content.kind() else {
                unreachable!("protocol inventory contains callable requirements");
            };
            requirement.ordinal()
        });
        let requirements = requirements
            .into_iter()
            .map(|requirement| {
                self.check_protocol_requirement(
                    inference_root,
                    requirement,
                    &complete_environment,
                    this_type,
                )
            })
            .collect();

        ProtocolSignature::new(constructor, declaration, parameters, requirements, poisoned)
    }

    fn check_protocol_requirement(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        indexed: crate::IndexedRequirement<'syntax>,
        interface_environment: &RigidGenericEnvironment,
        this_type: CheckedTypeTerm,
    ) -> ProtocolRequirementSignature {
        // Lookup exposes a generic requirement through its outer generic
        // declaration, but callable checking targets the inner requirement
        // content. Preserve both identities so later matching can compare local
        // generic binders and still map the source-visible declaration.
        let exposed_declaration = self
            .declarations
            .reference_to_content(indexed.exposed_content);
        let local_generic = indexed.generic_content.map(|generic_content| {
            let declaration = self.declarations.reference_to_content(generic_content);
            let generic = self
                .declarations
                .content(generic_content)
                .expect("an indexed generic requirement should resolve");
            let DeclContentKind::Generic(generic) = generic.kind().clone() else {
                unreachable!("generic requirement content has generic kind");
            };
            let syntax = indexed
                .syntax
                .signature()
                .generic_parameters()
                .expect("generic requirement identity retains syntax")
                .parameters();
            let telescope = self.check_written_generic_parameters(
                inference_root,
                crate::WrittenGenericTelescopeInput {
                    generic_declaration: declaration,
                    parameter_syntax: syntax,
                    parameter_bindings: generic.parameters(),
                    ambient: interface_environment,
                    supports_requirements: false,
                },
            );
            GenericSignature {
                declaration,
                parameters: telescope.parameters,
                written_parameter_count: syntax.len(),
                requirements: Vec::new(),
                poisoned: telescope.poisoned,
                inner_declaration: DeclRef::new(
                    generic.inner_content(),
                    declaration.substitutions(),
                ),
            }
        });

        // A requirement-local telescope extends, rather than replaces, the
        // interface telescope. The callable signature can consequently mention
        // `This`, protocol parameters, and its own parameters, while contextual
        // `this` is fixed to the protocol's rigid subject.
        let callable_declaration = local_generic.as_ref().map_or_else(
            || {
                self.declarations
                    .reference_to_content(indexed.requirement_content)
            },
            GenericSignature::inner_declaration,
        );
        let visible = local_generic.as_ref().map_or_else(
            || interface_environment.clone(),
            |generic| interface_environment.extend(generic.parameters(), generic.requirements()),
        );
        let signature = self.check_callable_signature_syntax(
            inference_root,
            indexed.syntax.signature(),
            indexed.signature_scope,
            visible.parameters(),
            Some(this_type),
            &[],
        );
        let content = self
            .declarations
            .content(indexed.requirement_content)
            .expect("an indexed requirement should resolve");
        let DeclContentKind::FunctionRequirement(requirement) = content.kind() else {
            unreachable!("protocol inventory contains callable requirements");
        };
        let operator_declaration = self.operator_metadata.as_ref().and_then(|metadata| {
            metadata
                .operator_for_callable(exposed_declaration)
                .expect("indexed protocol requirements share the metadata program owner")
        });

        ProtocolRequirementSignature::new(
            requirement.ordinal(),
            CallableContract::new(
                exposed_declaration,
                local_generic,
                callable_declaration,
                operator_declaration,
                signature,
            ),
        )
    }

    fn recover_protocol_signature_cycle(
        &mut self,
        constructor: ProtocolConstructorID,
        cycle: &[SemanticQuery],
    ) -> ProtocolSignature {
        let constructor_data = self
            .protocols
            .constructor(constructor)
            .expect("a protocol cycle names an indexed constructor");
        let declaration = constructor_data.declaration();
        let span = self
            .declaration_query_span(SemanticQuery::ProtocolSignature(constructor))
            .expect("an indexed interface retains a diagnostic span");
        self.semantic_database.emit_diagnostic(
            Diagnostic::new(
                Severity::Error,
                "cyclic dependency while checking interface requirements",
                Label::new(span, "this interface contract depends on itself"),
            )
            .with_note(format!(
                "semantic query cycle contains {} dependency edges",
                cycle.len().saturating_sub(1)
            )),
        );

        ProtocolSignature::poisoned(constructor, declaration)
    }

    // ## Proposition Specialization
    //
    // A proposition carries the complete argument frame for a protocol,
    // including its subject. Specialization normalizes the outer rigid terms
    // through that frame while preserving requirement-local binders as fresh
    // rigid identities. It is a pure derivation from an interned proposition and
    // a protocol signature, so re-entry indicates an internal dependency error
    // rather than a recoverable source-language cycle.

    /// Instantiates a checked protocol contract through one proposition frame.
    pub(super) fn query_specialized_protocol_signature(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        proposition: ProtocolPropositionID,
    ) -> SpecializedProtocolSignature {
        let query = SemanticQuery::SpecializedProtocolSignature(proposition);
        let query_span = self.declaration_query_span(query);
        match self.semantic_database.begin(query) {
            SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::SpecializedProtocolSignature(signature) = *fact else {
                    panic!("a specialized-protocol query must cache its signature");
                };
                signature
            }
            SemanticQueryEvaluation::Start => {
                let root = self
                    .solver
                    .begin_inference_root(
                        &self.types,
                        parent_root,
                        InferenceRootBoundary::Declaration(
                            query_span.expect("a proposition retains its interface span"),
                        ),
                    )
                    .expect("a cold specialized protocol begins one declaration root");
                let signature = self.compute_specialized_protocol_signature(&root, proposition);
                let signature = self.finish_declaration_inference(root, query_span, signature);
                self.semantic_database.finish(
                    query,
                    SemanticFact::SpecializedProtocolSignature(signature.clone()),
                );
                signature
            }
            SemanticQueryEvaluation::Cycle(cycle) => panic!(
                "specialized protocol normalization must be acyclic, but re-entered through {:?}",
                cycle.path()
            ),
        }
    }

    fn compute_specialized_protocol_signature(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        proposition: ProtocolPropositionID,
    ) -> SpecializedProtocolSignature {
        // Proposition interning validates the constructor and stores the exact
        // declaration reference whose substitutions form the normalization
        // environment. The unspecialized protocol remains the single source of
        // checked requirement structure.
        let proposition_data = self
            .protocols
            .proposition(proposition)
            .expect("a specialized-protocol query targets an interned proposition")
            .clone();
        let template =
            self.query_protocol_signature(Some(inference_root), proposition_data.constructor());
        let normalizer = CompileTimeNormalizer::new(
            &self.types,
            &self.declarations,
            &self.protocols,
            &self.semantic_database,
            &self.compile_time_terms,
        );
        let environment = normalizer
            .environment_for(proposition_data.declaration().substitutions())
            .expect("an interned proposition retains a valid normalization environment");

        // Poison belongs to the source protocol query. Preserve that provenance
        // and expose no partially specialized contracts, rather than diagnosing
        // each downstream conformance as independently malformed.
        let poisoned = template.contains_error();
        let requirements = if poisoned {
            Vec::new()
        } else {
            template
                .requirements()
                .iter()
                .map(|requirement| {
                    self.specialize_protocol_requirement(
                        requirement,
                        proposition_data.declaration().substitutions(),
                        &environment,
                    )
                })
                .collect()
        };

        SpecializedProtocolSignature::new(
            proposition,
            proposition_data.declaration(),
            requirements,
            poisoned,
        )
    }

    fn specialize_protocol_requirement(
        &mut self,
        requirement: &ProtocolRequirementSignature,
        substitutions: crate::SubstitutionEnvironmentID,
        environment: &crate::NormalizationEnvironment,
    ) -> ProtocolRequirementSignature {
        let source = requirement.contract();

        // Outer proposition substitutions must not capture a generic parameter
        // declared by the requirement itself. First recontextualize every local
        // declaration and allocate its new rigid type identity. Collecting the
        // entire replacement relation before normalizing declared types lets a
        // local parameter type refer to another binder in the same telescope.
        let mut local_rigid_replacements = Vec::new();
        let rebound_local_parameters = source
            .local_generic
            .as_ref()
            .map(|generic| {
                generic
                    .parameters()
                    .iter()
                    .copied()
                    .map(|parameter| {
                        let declaration =
                            DeclRef::new(parameter.declaration().content(), substitutions);
                        let type_term = parameter.type_term().map(|old_type| {
                            let name = self
                                .declarations
                                .binding(parameter.binding())
                                .and_then(|binding| binding.name().text())
                                .unwrap_or("<generic requirement parameter>")
                                .to_owned();
                            let new_type =
                                self.types.rigid_parameter_type(declaration, &name).expect(
                                    "specialized requirement parameters belong to this program",
                                );
                            local_rigid_replacements.push((old_type, new_type));
                            new_type
                        });
                        (parameter, declaration, type_term)
                    })
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        let normalizer = CompileTimeNormalizer::new(
            &self.types,
            &self.declarations,
            &self.protocols,
            &self.semantic_database,
            &self.compile_time_terms,
        );

        // Rebuild the local generic signature in two dimensions: normalization
        // substitutes protocol-level terms, while rebinding replaces the source
        // requirement's local rigid identities. The resulting telescope is
        // therefore specialized to the proposition but remains parametric in
        // the requirement's own binders.
        let local_generic = source.local_generic.as_ref().map(|generic| {
            let mut parameters = Vec::with_capacity(generic.parameters().len());
            for (parameter, declaration, type_term) in rebound_local_parameters.iter().copied() {
                let normalized_declared = normalizer
                    .normalize_checked_type(parameter.declared_type(), environment)
                    .expect("a checked requirement type should instantiate");
                let declared_type =
                    self.rebind_local_rigid_type(normalized_declared, &local_rigid_replacements);
                parameters.push(GenericParameterSignature {
                    binding: parameter.binding(),
                    declaration,
                    term: CompileTimeTerm::RigidParameter(declaration),
                    declared_type,
                    type_term,
                });
            }
            GenericSignature {
                declaration: DeclRef::new(generic.declaration().content(), substitutions),
                parameters,
                written_parameter_count: generic.written_parameter_count(),
                requirements: Vec::new(),
                poisoned: false,
                inner_declaration: DeclRef::new(
                    generic.inner_declaration().content(),
                    substitutions,
                ),
            }
        });

        // Callable parameter and result types follow the same two-part
        // substitution, while external labels copy the source contract exactly.
        // Declaration references receive the proposition frame as well, so the
        // exposed name, optional generic shell, and callable content all denote
        // one coherent specialized contract.
        //
        let instantiate_type = |checked_type| {
            let normalized = normalizer
                .normalize_checked_type(checked_type, environment)
                .expect("a checked requirement callable type should instantiate");
            self.rebind_local_rigid_type(normalized, &local_rigid_replacements)
        };
        let signature = CallableSignature {
            parameters: source
                .signature()
                .parameters()
                .iter()
                .map(|parameter| {
                    CallableParameterSignature::new(
                        parameter.external_label().map(str::to_owned),
                        instantiate_type(parameter.checked_type()),
                    )
                })
                .collect(),
            effects: source.signature().effects(),
            return_type: instantiate_type(source.signature().return_type()),
            poisoned: source.signature().contains_error(),
        };
        let exposed_declaration =
            DeclRef::new(source.exposed_declaration().content(), substitutions);
        let callable_declaration =
            DeclRef::new(source.callable_declaration().content(), substitutions);

        ProtocolRequirementSignature::new(
            requirement.ordinal(),
            CallableContract::new(
                exposed_declaration,
                local_generic,
                callable_declaration,
                source.operator_declaration(),
                signature,
            ),
        )
    }

    /// Replaces requirement-local rigid identities throughout one checked type.
    ///
    /// Protocol specialization first substitutes the enclosing interface
    /// telescope, then creates fresh identities for a requirement's own local
    /// binders. Function descriptors can contain those identities recursively,
    /// so rebinding rebuilds their complete structure instead of considering
    /// only the outer checked term.
    ///
    fn rebind_local_rigid_type(
        &self,
        checked_type: CheckedTypeTerm,
        replacements: &[(CheckedTypeTerm, CheckedTypeTerm)],
    ) -> CheckedTypeTerm {
        if let Some(replacement) = replacements
            .iter()
            .find_map(|(source, destination)| (*source == checked_type).then_some(*destination))
        {
            return replacement;
        }
        let Some(function_type) = self.types.function_type_data(checked_type) else {
            return checked_type;
        };
        let parameters = function_type
            .parameters()
            .iter()
            .map(|parameter| {
                CallableParameterSignature::new(
                    parameter.external_label().map(str::to_owned),
                    self.rebind_local_rigid_type(parameter.checked_type(), replacements),
                )
            })
            .collect::<Vec<_>>();
        let result_type = self.rebind_local_rigid_type(function_type.result_type(), replacements);

        self.types
            .intern_function_type(parameters, function_type.effects(), result_type)
            .expect("rebound requirement types retain the active semantic owner")
    }

    // ## Implementation Headers
    //
    // An implementation header determines the rigid parameters in scope, the
    // type whose namespace is extended, and—when present—the exact protocol
    // proposition being claimed. It deliberately does not inspect members.
    // Callable checking can therefore demand this fact to interpret contextual
    // `this`; conformance checking can later demand those callable signatures
    // without returning to an unfinished header query.

    /// Demands target and proposition knowledge without inspecting members.
    pub(super) fn query_implementation_signature(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        declaration: DeclRef,
    ) -> ImplementationSignature {
        let query = SemanticQuery::ImplementationSignature(declaration);
        let query_span = self.declaration_query_span(query);
        match self.semantic_database.begin(query) {
            SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::ImplementationSignature(signature) = *fact else {
                    panic!("an implementation-signature query must cache its signature");
                };
                signature
            }
            SemanticQueryEvaluation::Start => {
                let root = self
                    .solver
                    .begin_inference_root(
                        &self.types,
                        parent_root,
                        InferenceRootBoundary::Declaration(
                            query_span.expect("an implementation query retains its source span"),
                        ),
                    )
                    .expect("a cold implementation signature begins one declaration root");
                let signature = self.compute_implementation_signature(&root, declaration);
                let signature = self.finish_declaration_inference(root, query_span, signature);
                self.semantic_database.finish(
                    query,
                    SemanticFact::ImplementationSignature(signature.clone()),
                );
                signature
            }
            SemanticQueryEvaluation::Cycle(cycle) => {
                self.recover_implementation_signature_cycle(declaration, cycle.path())
            }
        }
    }

    fn compute_implementation_signature(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        declaration: DeclRef,
    ) -> ImplementationSignature {
        // Nested implementations inherit the complete rigid environment of
        // their owner. Their own generic signature extends that environment
        // before the target expression is resolved, so a target may depend on
        // either layer without rechecking either parameter list here.
        let indexed = self
            .indexed_implementations
            .iter()
            .copied()
            .find(|indexed| indexed.exposed_content == declaration.content())
            .expect("implementation-signature queries target indexed implementations");
        let outer = self.rigid_environment_for_owner(inference_root, indexed.owning_implementation);
        let own_parameters = indexed.generic_content.map_or_else(Vec::new, |content| {
            let declaration = self.declarations.reference_to_content(content);
            self.query_generic_signature(Some(inference_root), declaration)
                .parameters()
                .to_vec()
        });
        let complete = outer.extend(&own_parameters, &[]);
        let target_type = self.resolve_rigid_type_expression(
            inference_root,
            indexed.syntax.implemented_type(),
            indexed.telescope_scope,
            complete.parameters(),
        );

        // As with protocols, ignored constraints would make the fact unsound.
        // Record the target for diagnostic recovery, but poison the header so it
        // cannot become a conformance proposition.
        let poisoned = if let Some(where_clause) = indexed.syntax.where_clause() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "implementation `where` constraints are not checked yet",
                    Label::new(
                        where_clause.span(),
                        "conditional template applicability is not represented yet",
                    ),
                ),
            );
            true
        } else {
            false
        };

        // Plain implementations need only their target namespace. A healthy
        // conformance header additionally specializes its named interface with
        // the target as `This`; that exact proposition becomes the bridge to
        // specialized requirement checking.
        let implementation_content = self
            .declarations
            .content(indexed.implementation_content)
            .expect("an indexed implementation should resolve");
        let DeclContentKind::Implementation(implementation_kind) = implementation_content.kind()
        else {
            unreachable!("implementation identity has implementation content");
        };
        let kind = implementation_kind.kind();
        let proposition = if kind == ImplementationKind::Conformance
            && !target_type.contains_error()
            && !poisoned
        {
            self.check_conformance_header(
                inference_root,
                indexed,
                target_type,
                complete.parameters(),
            )
        } else {
            None
        };
        let implementation =
            DeclRef::new(indexed.implementation_content, declaration.substitutions());

        ImplementationSignature::new(
            declaration,
            implementation,
            complete.parameters().to_vec(),
            target_type,
            kind,
            proposition,
            poisoned,
        )
    }

    pub(super) fn rigid_environment_for_owner(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        owner: Option<crate::DeclContentID>,
    ) -> RigidGenericEnvironment {
        let Some(owner) = owner else {
            return RigidGenericEnvironment::default();
        };
        let owner = self
            .indexed_implementations
            .iter()
            .find(|indexed| indexed.implementation_content == owner)
            .expect("a nested declaration retains its indexed implementation owner")
            .exposed_content;
        let declaration = self.declarations.reference_to_content(owner);
        let signature = self.query_implementation_signature(Some(inference_root), declaration);
        RigidGenericEnvironment::from_parameters(signature.parameters())
    }

    fn check_conformance_header(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        indexed: crate::IndexedImplementation<'syntax>,
        target_type: CheckedTypeTerm,
        parameters: &[GenericParameterSignature],
    ) -> Option<ProtocolPropositionID> {
        // The surface prefix contributes only the written protocol arguments;
        // the implementation target supplies the implicit leading `This`.
        // Resolve names and compile-time argument terms before constructing the
        // complete specialization so that malformed syntax cannot intern a
        // partial proposition.
        let prefix = indexed
            .syntax
            .conformance()
            .expect("conformance implementation syntax retains its prefix");
        let (constructor, written_arguments) = self.resolve_interface_application(
            inference_root,
            prefix.interface_expression(),
            indexed.telescope_scope,
            parameters,
        )?;

        // The protocol signature is the authority for the full telescope. A
        // poisoned signature already owns its diagnostic, and an arity mismatch
        // is diagnosed in terms of written arguments because `This` is implicit
        // at the conformance site.
        let protocol = self.query_protocol_signature(Some(inference_root), constructor);
        if protocol.contains_error() {
            return None;
        }
        let constructor_data = self
            .protocols
            .constructor(constructor)
            .expect("a resolved protocol constructor should remain interned");
        if written_arguments.len() + 1 != protocol.parameters().len() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "wrong number of interface arguments in implementation",
                    Label::new(
                        prefix.interface_expression().span(),
                        format!(
                            "expected {} written arguments but found {}",
                            protocol.parameters().len().saturating_sub(1),
                            written_arguments.len()
                        ),
                    ),
                ),
            );
            return None;
        }

        // Generic specialization expects a signature for the constructor being
        // applied. Reconstruct that view from the checked protocol fact, then
        // prepend the target type to the written argument list.
        let generic_content = self
            .declarations
            .content(protocol.declaration().content())
            .expect("a protocol constructor declaration should resolve");
        let DeclContentKind::Generic(generic) = generic_content.kind() else {
            unreachable!("protocol constructors are generic content");
        };
        let generic_signature = GenericSignature {
            declaration: protocol.declaration(),
            parameters: protocol.parameters().to_vec(),
            written_parameter_count: protocol.parameters().len(),
            requirements: Vec::new(),
            poisoned: false,
            inner_declaration: DeclRef::new(
                generic.inner_content(),
                protocol.declaration().substitutions(),
            ),
        };
        let mut arguments = Vec::with_capacity(written_arguments.len() + 1);
        arguments.push(SpecializationArgument::CompileTime(
            target_type.as_compile_time_term(),
        ));
        arguments.extend(written_arguments);

        // Preparation validates and canonicalizes every argument without
        // mutating the declaration store. Only a completely valid plan is
        // committed; the resulting exact declaration reference and canonical
        // argument tuple jointly identify the proposition used by all later
        // specialization and conformance queries.
        let prepared = match prepare_generic_specialization_with_signature(
            self.specialization_context(),
            constructor_data.declaration(),
            &generic_signature,
            arguments,
        ) {
            Ok(prepared) => prepared,
            Err(error) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "could not specialize interface in implementation header",
                        Label::new(prefix.interface_expression().span(), error.to_string()),
                    ),
                );
                return None;
            }
        };
        let canonical_arguments = prepared.canonical_arguments().to_vec().into_boxed_slice();
        let specialized_protocol = prepared
            .commit(&mut self.declarations)
            .expect("a validated interface application remains committable");
        self.protocols
            .intern_proposition(
                &mut self.types,
                &self.declarations,
                constructor,
                specialized_protocol,
                canonical_arguments,
            )
            .map_err(|error| {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "could not form protocol proposition",
                        Label::new(prefix.interface_expression().span(), error.to_string()),
                    ),
                );
            })
            .ok()
    }

    fn resolve_interface_application(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        scope: crate::ScopeID,
        parameters: &[GenericParameterSignature],
    ) -> Option<(ProtocolConstructorID, Vec<SpecializationArgument>)> {
        let expression = expression.unparenthesized();
        let (base, arguments): (&crate::IdentifierExpressionSyntax, &[ExpressionSyntax]) =
            match expression {
                ExpressionSyntax::Identifier(base) => (base, &[]),
                ExpressionSyntax::GenericApplication(application) => {
                    let ExpressionSyntax::Identifier(base) = application.base().unparenthesized()
                    else {
                        self.diagnose_interface_expression(inference_root, expression);
                        return None;
                    };
                    (base, application.arguments())
                }
                _ => {
                    self.diagnose_interface_expression(inference_root, expression);
                    return None;
                }
            };
        let declarations = match self.declarations.lookup(scope, base.name().text()) {
            NameLookup::NotFound => Vec::new(),
            NameLookup::Unique(candidate) => vec![candidate.declaration()],
            NameLookup::Overloaded(overloads) => {
                match self.validated_overload_candidates(inference_root, &overloads) {
                    OverloadCandidateValidation::Valid(candidates) => candidates
                        .iter()
                        .map(|candidate| candidate.declaration())
                        .collect(),
                    OverloadCandidateValidation::Invalid => return None,
                    OverloadCandidateValidation::Deferred => {
                        self.report_overload_use_diagnostic(
                            inference_root,
                            &overloads,
                            Self::interface_expression_diagnostic(expression),
                        );
                        return None;
                    }
                }
            }
        };
        let constructors = declarations
            .into_iter()
            .filter_map(|declaration| {
                self.protocols
                    .constructor_for_declaration(declaration)
                    .map(|constructor| (declaration, constructor))
            })
            .collect::<Vec<_>>();
        let [(_, constructor)] = constructors.as_slice() else {
            self.diagnose_interface_expression(inference_root, expression);
            return None;
        };
        let environment = FunctionBodyEnvironment {
            body_scope: scope,
            exit_target: None,
            generic_parameters: parameters,
            generic_requirements: &[],
            function_parameters: &[],
            local_bindings: None,
            current_local_introduction: None,
        };
        let mut checked_arguments = Vec::with_capacity(arguments.len());
        for argument in arguments {
            checked_arguments.push(self.pre_check_compile_time_argument(
                inference_root,
                argument,
                &environment,
            )?);
        }

        Some((*constructor, checked_arguments))
    }

    /// Elaborates one generic conformance constraint into the same canonical
    /// proposition representation used by implementation headers.
    pub(super) fn check_generic_conformance_proposition(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        subject: SpecializationArgument,
        expression: &ExpressionSyntax,
        scope: crate::ScopeID,
        parameters: &[GenericParameterSignature],
    ) -> Option<ProtocolPropositionID> {
        let (constructor, written_arguments) =
            self.resolve_interface_application(inference_root, expression, scope, parameters)?;
        let protocol = self.query_protocol_signature(Some(inference_root), constructor);
        if protocol.contains_error() {
            return None;
        }
        if written_arguments.len() + 1 != protocol.parameters().len() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "wrong number of interface arguments in generic constraint",
                    Label::new(
                        expression.span(),
                        format!(
                            "expected {} written arguments but found {}",
                            protocol.parameters().len().saturating_sub(1),
                            written_arguments.len()
                        ),
                    ),
                ),
            );
            return None;
        }
        let constructor_data = self
            .protocols
            .constructor(constructor)
            .expect("a resolved protocol constructor remains interned");
        let generic_content = self
            .declarations
            .content(protocol.declaration().content())
            .expect("a protocol constructor declaration resolves");
        let DeclContentKind::Generic(generic) = generic_content.kind() else {
            unreachable!("protocol constructors are generic content");
        };
        let constructor_declaration = constructor_data.declaration();
        let generic_signature = GenericSignature {
            declaration: protocol.declaration(),
            parameters: protocol.parameters().to_vec(),
            written_parameter_count: protocol.parameters().len(),
            requirements: Vec::new(),
            poisoned: false,
            inner_declaration: DeclRef::new(
                generic.inner_content(),
                protocol.declaration().substitutions(),
            ),
        };
        let mut arguments = Vec::with_capacity(written_arguments.len() + 1);
        arguments.push(subject);
        arguments.extend(written_arguments);
        let arguments = arguments.into_iter().map(|argument| {
            let known_type = match argument {
                SpecializationArgument::CompileTime(CompileTimeTerm::RigidParameter(
                    declaration,
                )) => parameters
                    .iter()
                    .find(|parameter| parameter.declaration() == declaration)
                    .map(|parameter| parameter.declared_type()),
                SpecializationArgument::CompileTime(_)
                | SpecializationArgument::RuntimeOnly { .. } => None,
            };
            (argument, known_type)
        });
        let prepared = match prepare_generic_specialization_with_known_argument_types(
            self.specialization_context(),
            constructor_declaration,
            &generic_signature,
            arguments,
        ) {
            Ok(prepared) => prepared,
            Err(error) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "could not specialize interface in generic constraint",
                        Label::new(expression.span(), error.to_string()),
                    ),
                );
                return None;
            }
        };
        let canonical_arguments = prepared.canonical_arguments().to_vec().into_boxed_slice();
        let specialized_protocol = prepared
            .commit(&mut self.declarations)
            .expect("a validated generic constraint remains committable");
        self.protocols
            .intern_proposition(
                &mut self.types,
                &self.declarations,
                constructor,
                specialized_protocol,
                canonical_arguments,
            )
            .map_err(|error| {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "could not form generic conformance proposition",
                        Label::new(expression.span(), error.to_string()),
                    ),
                );
            })
            .ok()
    }

    fn diagnose_interface_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
    ) {
        self.emit_inference_diagnostic(
            inference_root,
            Self::interface_expression_diagnostic(expression),
        );
    }

    fn interface_expression_diagnostic(expression: &ExpressionSyntax) -> Diagnostic {
        Diagnostic::new(
            Severity::Error,
            "expected an interface constructor",
            Label::new(
                expression.span(),
                "this expression does not uniquely denote a surface interface",
            ),
        )
    }

    fn recover_implementation_signature_cycle(
        &mut self,
        declaration: DeclRef,
        cycle: &[SemanticQuery],
    ) -> ImplementationSignature {
        let indexed = self
            .indexed_implementations
            .iter()
            .copied()
            .find(|indexed| indexed.exposed_content == declaration.content())
            .expect("an implementation cycle names indexed content");
        self.semantic_database.emit_diagnostic(
            Diagnostic::new(
                Severity::Error,
                "cyclic dependency while checking implementation header",
                Label::new(
                    indexed.syntax.implement_token().span(),
                    "this implementation target depends on itself",
                ),
            )
            .with_note(format!(
                "semantic query cycle contains {} dependency edges",
                cycle.len().saturating_sub(1)
            )),
        );
        ImplementationSignature::new(
            declaration,
            DeclRef::new(indexed.implementation_content, declaration.substitutions()),
            Vec::new(),
            self.types.error(),
            indexed
                .syntax
                .conformance()
                .map_or(ImplementationKind::Plain, |_| {
                    ImplementationKind::Conformance
                }),
            None,
            true,
        )
    }

    // ## Conformance Requirement Maps
    //
    // A conformance template joins the preceding fact layers. Its header yields
    // a proposition, proposition specialization yields the required contracts,
    // and callable signatures yield possible implementations. The operation
    // succeeds only when every requirement selects one exact signature; no
    // partial map is published and no selected body is demanded here.

    /// Demands one complete parametric requirement map.
    pub(super) fn query_conformance_template(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        declaration: DeclRef,
    ) -> Option<ConformanceTemplate> {
        let query = SemanticQuery::ConformanceTemplate(declaration);
        let query_span = self.declaration_query_span(query);
        match self.semantic_database.begin(query) {
            SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::ConformanceTemplate(template) = *fact else {
                    panic!("a conformance-template query must cache its template");
                };
                template
            }
            SemanticQueryEvaluation::Start => {
                let root = self
                    .solver
                    .begin_inference_root(
                        &self.types,
                        parent_root,
                        InferenceRootBoundary::Declaration(
                            query_span.expect("a conformance query retains its source span"),
                        ),
                    )
                    .expect("a cold conformance template begins one declaration root");
                let template = self.compute_conformance_template(&root, declaration);
                let template = self.finish_declaration_inference(root, query_span, template);
                self.semantic_database
                    .finish(query, SemanticFact::ConformanceTemplate(template.clone()));
                template
            }
            SemanticQueryEvaluation::Cycle(cycle) => {
                self.recover_conformance_template_cycle(declaration, cycle.path())
            }
        }
    }

    fn compute_conformance_template(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        declaration: DeclRef,
    ) -> Option<ConformanceTemplate> {
        // Header and protocol poison already carry their root diagnostics. Stop
        // before member lookup so a malformed premise cannot produce a cascade
        // of missing-requirement errors.
        let header = self.query_implementation_signature(Some(inference_root), declaration);
        if header.contains_error() || header.kind() != ImplementationKind::Conformance {
            return None;
        }
        let proposition = header
            .proposition()
            .expect("a valid conformance header retains its proposition");
        let protocol = self.query_specialized_protocol_signature(Some(inference_root), proposition);
        if protocol.contains_error() {
            return None;
        }
        let indexed = self
            .indexed_implementations
            .iter()
            .copied()
            .find(|indexed| indexed.exposed_content == declaration.content())
            .expect("a conformance template targets indexed implementation content");

        // Member signatures must enter through their namespace fact before
        // requirement selection asks for them individually. Besides making
        // duplicate members declaration-owned errors, this ordering gives an
        // overloaded name inside another member signature an active validation
        // frame in which to defer its use-site diagnostic. Starting with the
        // individual signature would invert that dependency and manufacture a
        // callable-signature cycle.
        self.query_redeclaration_validation(Some(inference_root), indexed.member_scope);

        // Build the shape-only mapping in protocol declaration order. `?`
        // discards the local vector on the first signature-selection failure,
        // so the semantic database never publishes a partial template. Body
        // checking follows whole-declaration validation and cannot make this
        // inventory source-order dependent.
        let mut mappings = Vec::with_capacity(protocol.requirements().len());
        for requirement in protocol.requirements() {
            let selected =
                self.select_requirement_implementation(inference_root, indexed, requirement)?;
            mappings.push(ConformanceTemplateMapping::new(
                requirement.contract().exposed_declaration(),
                selected.declaration,
                selected.provenance,
            ));
        }

        Some(ConformanceTemplate::new(declaration, proposition, mappings))
    }

    // ### Two-Tier Exact Selection
    //
    // A requirement first considers declarations written directly in the
    // implementation body. If none is an exact match, lookup resumes in the
    // implementation's surrounding telescope and considers the nearest visible
    // name bucket. A same-name direct declaration with the wrong signature does
    // not shadow a matching fallback: it is evidence only about that declaration,
    // not evidence that the protocol requirement was intentionally implemented.
    //
    // Within either tier, exact operator role and canonical signature
    // equivalence are the sole selection rules. The checker performs no
    // conversion, overload ranking, or source-order tie breaking, because those
    // mechanisms could make conformance behavior depend on context that is not
    // visible in the requirement contract.

    fn select_requirement_implementation(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        implementation: crate::IndexedImplementation<'syntax>,
        requirement: &ProtocolRequirementSignature,
    ) -> Option<SelectedRequirementImplementation> {
        let name = self
            .declarations
            .binding_for_reference(requirement.contract().exposed_declaration())
            .and_then(|binding| binding.name().text())
            .expect("a protocol requirement retains its source name")
            .to_owned();
        let expected = requirement.contract();

        // Direct lookup deliberately stops at the implementation member scope.
        // One matching declaration wins immediately, while zero lets the
        // lexical fallback participate even when non-matching direct names
        // exist. Namespace validation has already rejected equivalent callable
        // signatures, so this exact comparison cannot produce two matches.
        let direct = self.requirement_candidates(
            inference_root,
            self.declarations
                .lookup_direct(implementation.member_scope, &name),
        );
        if let Some(selected) = self.exact_requirement_match(&direct, expected) {
            if !self.validate_requirement_implementation_capability(
                inference_root,
                requirement,
                selected,
            ) {
                return None;
            }
            return Some(SelectedRequirementImplementation {
                declaration: selected,
                provenance: RequirementImplementationProvenance::DirectMember,
            });
        }

        // Ordinary lookup at the surrounding telescope returns its nearest
        // visible bucket, preserving lexical shadowing outside the implementation
        // body. The same exact-selection and namespace-validity rules apply at
        // this tier.
        let visible = self.requirement_candidates(
            inference_root,
            self.declarations
                .lookup(implementation.telescope_scope, &name),
        );
        match self.exact_requirement_match(&visible, expected) {
            Some(selected) => {
                if !self.validate_requirement_implementation_capability(
                    inference_root,
                    requirement,
                    selected,
                ) {
                    return None;
                }
                Some(SelectedRequirementImplementation {
                    declaration: selected,
                    provenance: RequirementImplementationProvenance::LexicalFallback,
                })
            }
            None => {
                // A poisoned candidate's signature query already diagnosed the
                // root semantic failure. Otherwise report one conformance error,
                // distinguishing a missing name from same-name contracts that do
                // not exactly implement the requirement.
                if direct.encountered_poison || visible.encountered_poison {
                    return None;
                }
                let mut mismatches = direct
                    .contracts
                    .iter()
                    .chain(&visible.contracts)
                    .map(|(declaration, _)| *declaration)
                    .collect::<Vec<_>>();
                mismatches.sort_by_key(|declaration| declaration.content().index());
                mismatches.dedup();
                self.diagnose_unsatisfied_requirement(
                    inference_root,
                    implementation,
                    requirement,
                    &name,
                    &mismatches,
                );
                None
            }
        }
    }

    fn exact_requirement_match(
        &self,
        candidates: &RequirementCandidates,
        expected: &CallableContract,
    ) -> Option<DeclRef> {
        let mut matches = candidates
            .contracts
            .iter()
            .filter(|(_, contract)| {
                contract.exactly_matches(expected, &self.types, &self.protocols)
            })
            .map(|(declaration, _)| *declaration);
        let selected = matches.next();
        assert!(
            matches.next().is_none(),
            "a validated namespace cannot contain two signatures equivalent to one requirement"
        );
        selected
    }

    /// Stops exact callable matches that generic LIR cannot retain as evidence.
    ///
    /// Foreign functions and target operations remain ordinary direct callables
    /// and therefore participate fully in exact requirement matching. Current
    /// generic LIR has no witness-table representation for either kind, however.
    /// Rejecting the already-selected candidate here prevents publication of a
    /// conformance template that would later violate lowering invariants. Issue
    /// later implementation owns removing this compiler capability boundary; it is not a Lace
    /// language restriction.
    fn validate_requirement_implementation_capability(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        requirement: &ProtocolRequirementSignature,
        selected: DeclRef,
    ) -> bool {
        let content = self
            .declarations
            .content(selected.content())
            .expect("an exact requirement match retains indexed content");
        let (kind, candidate_label) = match content.kind() {
            DeclContentKind::ForeignFunction(_) => (
                "foreign function",
                "this exact requirement match is a foreign function",
            ),
            DeclContentKind::TargetOperation(_) => (
                "target operation",
                "this exact requirement match is a target operation",
            ),
            _ => return true,
        };
        let selected_span = self
            .diagnostic_name_span_for_declaration(selected)
            .unwrap_or_else(|| self.declaration_span(selected));
        let requirement = requirement.contract().exposed_declaration();
        let requirement_span = self
            .diagnostic_name_span_for_declaration(requirement)
            .unwrap_or_else(|| self.declaration_span(requirement));
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                format!("generic LIR cannot retain {kind} requirement implementations yet"),
                Label::new(selected_span, candidate_label),
            )
            .with_secondary_label(Label::new(
                requirement_span,
                "selected to satisfy this interface requirement",
            ))
            .with_note(
                "direct calls remain supported; generic LIR cannot retain this callable in conformance evidence yet",
            )
            .with_note("later implementation owns foreign and target-operation generic-LIR representation"),
        );
        false
    }

    fn requirement_candidates(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        lookup: NameLookup,
    ) -> RequirementCandidates {
        let declarations = match lookup {
            NameLookup::NotFound => Vec::new(),
            NameLookup::Unique(candidate) => vec![candidate.declaration()],
            NameLookup::Overloaded(overloads) => {
                let OverloadCandidateValidation::Valid(candidates) =
                    self.validated_overload_candidates(inference_root, &overloads)
                else {
                    return RequirementCandidates {
                        contracts: Vec::new(),
                        encountered_poison: true,
                    };
                };
                candidates
                    .iter()
                    .map(|candidate| candidate.declaration())
                    .collect()
            }
        };
        let mut contracts = Vec::new();
        let mut encountered_poison = false;
        for declaration in declarations {
            let Some(contract) =
                self.callable_contract_for_declaration(inference_root, declaration)
            else {
                continue;
            };
            if contract.contains_error() {
                encountered_poison = true;
            } else {
                contracts.push((declaration, contract));
            }
        }

        RequirementCandidates {
            contracts,
            encountered_poison,
        }
    }

    fn callable_contract_for_declaration(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        declaration: DeclRef,
    ) -> Option<CallableContract> {
        let content = self
            .declarations
            .content(declaration.content())?
            .kind()
            .clone();
        match content {
            DeclContentKind::Function(_)
            | DeclContentKind::ForeignFunction(_)
            | DeclContentKind::KernelIntrinsic(_)
            | DeclContentKind::TargetOperation(_) => {
                let signature = self.query_callable_signature(Some(inference_root), declaration);
                let operator_declaration = self.operator_metadata.as_ref().and_then(|metadata| {
                    metadata
                        .operator_for_callable(declaration)
                        .expect("requirement candidates share the metadata program owner")
                });
                Some(CallableContract::new(
                    declaration,
                    None,
                    declaration,
                    operator_declaration,
                    signature,
                ))
            }
            DeclContentKind::Generic(generic)
                if self
                    .declarations
                    .content(generic.inner_content())
                    .is_some_and(|inner| matches!(inner.kind(), DeclContentKind::Function(_))) =>
            {
                let generic_signature =
                    self.query_generic_signature(Some(inference_root), declaration);
                let callable = self.query_callable_signature(
                    Some(inference_root),
                    generic_signature.inner_declaration(),
                );
                let operator_declaration = self.operator_metadata.as_ref().and_then(|metadata| {
                    metadata
                        .operator_for_callable(declaration)
                        .expect("generic requirement candidates share the metadata program owner")
                });
                Some(CallableContract::new(
                    declaration,
                    Some(generic_signature.clone()),
                    generic_signature.inner_declaration(),
                    operator_declaration,
                    callable,
                ))
            }
            DeclContentKind::Alias(_)
            | DeclContentKind::Struct(_)
            | DeclContentKind::FunctionParameter(_)
            | DeclContentKind::Generic(_)
            | DeclContentKind::GenericParameter(_)
            | DeclContentKind::Protocol(_)
            | DeclContentKind::FunctionRequirement(_)
            | DeclContentKind::FunctionRequirementParameter(_)
            | DeclContentKind::Implementation(_)
            | DeclContentKind::BuiltinType(_)
            | DeclContentKind::TargetCarrier(_)
            | DeclContentKind::TargetPointerConstructor(_) => None,
        }
    }

    fn diagnose_unsatisfied_requirement(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        implementation: crate::IndexedImplementation<'syntax>,
        requirement: &ProtocolRequirementSignature,
        name: &str,
        candidates: &[DeclRef],
    ) {
        let predicate = if candidates.is_empty() {
            "is missing"
        } else {
            "has no exact match"
        };
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            format!("requirement `{name}` {predicate}"),
            Label::new(
                implementation.syntax.implement_token().span(),
                "this conformance does not provide the required callable contract",
            ),
        )
        .with_secondary_label(Label::new(
            self.declaration_span(requirement.contract().exposed_declaration()),
            "required by this interface",
        ));
        for candidate in candidates {
            diagnostic = diagnostic.with_secondary_label(Label::new(
                self.declaration_span(*candidate),
                "same-name callable has a different canonical signature",
            ));
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    fn declaration_span(&self, declaration: DeclRef) -> crate::Span {
        let content = self
            .declarations
            .content(declaration.content())
            .expect("a diagnostic declaration should resolve");
        self.declarations
            .declaration_span_for_binding(content.binding())
            .expect("source declarations retain full diagnostic spans")
    }

    fn recover_conformance_template_cycle(
        &mut self,
        declaration: DeclRef,
        cycle: &[SemanticQuery],
    ) -> Option<ConformanceTemplate> {
        let indexed = self
            .indexed_implementations
            .iter()
            .copied()
            .find(|indexed| indexed.exposed_content == declaration.content())
            .expect("a conformance cycle names indexed content");
        self.semantic_database.emit_diagnostic(
            Diagnostic::new(
                Severity::Error,
                "cyclic dependency while matching conformance requirements",
                Label::new(
                    indexed.syntax.implement_token().span(),
                    "this conformance template depends on itself",
                ),
            )
            .with_note(format!(
                "semantic query cycle contains {} dependency edges",
                cycle.len().saturating_sub(1)
            )),
        );
        None
    }
}
