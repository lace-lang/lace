//! Checked-program to generic-LIR identity translation.
//!
//! # Problem
//!
//! Checked HIR still names declarations, types, specialization frames, and
//! witnesses in semantic arenas. A backend-independent IR cannot borrow those
//! arenas or reconstruct their decisions later: doing so would make lowering
//! repeat lookup, inference, overload resolution, or conformance search. The
//! translation must instead copy the complete reachable meaning into one new
//! owner while preserving the distinction between declaration templates and
//! references to those templates under substitutions.
//!
//! Two properties make this more than a tree walk. Calls may reach later,
//! recursive, prelude, and implementation-owned functions, so identities must
//! exist before bodies use them. Lowering one signature or witness may also
//! discover declarations absent from executable HIR. Finally, dependent generic
//! arguments must be typed left-to-right under earlier substitutions, and equal
//! normalized terms, frames, propositions, and witnesses must share identity.
//!
//! # Approach
//!
//! [`Lowerer::lower`] makes those dependencies explicit as an atomic sequence:
//!
//! 1. reserve presentation roots and all compiler-inventoried implementations;
//! 2. discover the transitive executable-reference closure before linkage is
//!    assigned;
//! 3. populate declaration-shaped arenas to a fixed point;
//! 4. lower each function body once under its retained generic environment;
//! 5. populate any structure discovered while lowering bodies; and
//! 6. publish the completed graph through generic-LIR validation.
//!
//! Reservation and population are separate operations. Every `ensure_*`
//! routine allocates an owner-qualified identity and records its semantic key;
//! `populate_*` routines later fill the corresponding slot. Compile-time terms
//! and evidence use structural interning instead because their equality, rather
//! than source order, defines specialization identity. The validation performed
//! by [`GenericLIRProgram`](crate::GenericLIRProgram) is the final construction
//! boundary: an incomplete or internally inconsistent graph never escapes.

use std::collections::{HashMap, HashSet};

use lace_sema::{
    BuiltinType, CheckedProgram, CheckedTypeTerm, CompileTimeIntrinsic, CompileTimeNormalForm,
    ConcreteValue, ConformanceEvidence, ConformanceWitnessID, DeclBindingID, DeclContentID,
    DeclContentKind, DeclName, DeclOrigin, DeclRef, GenericConformanceRequirement,
    GenericParameterSignature, HIRBindingPattern, HIRBindingStatement, HIRBlock,
    HIRBooleanLiteralExpression, HIRCoercionExpression, HIRControlTransferTargetID, HIRDeclaration,
    HIRExpression, HIRFunction, HIRFunctionCompletion, HIRIntegerLiteralExpression,
    HIRLocalBinding, HIRParameterReferenceExpression, HIRPlace, HIRPlaceReadExpression,
    HIRStatement, HIRUnitExpression, ImplementationKind, KernelIntrinsic, LocalBindingID,
    NeutralCompileTimeTerm, NormalizationEnvironment, ProtocolConstructorID, ProtocolPropositionID,
    ProtocolSignature, SemanticFact, SemanticQuery, SubstitutionEnvironment,
    SubstitutionEnvironmentID, SynthesizedDeclRole, TypeConvertibilityWitness, TypeData, TypeID,
};
use lace_source::Span;

use crate::generic_cfg_builder::{GenericLIRCFGConstructionError, GenericLIRFunctionBuilder};
use crate::*;

/// Preserves a complete checked program without choosing concrete instances.
///
/// Translation is atomic for the current generic-LIR vocabulary. A valid
/// checked construct that still lacks a generic-LIR representation returns a
/// structured [`LoweringError`] before any partial program becomes observable;
/// malformed HIR remains an internal invariant violation.
pub fn lower_checked_program(program: &CheckedProgram) -> Result<GenericLIRProgram, LoweringError> {
    Lowerer::new(program).lower()
}

type RequirementKey = (DeclContentID, usize);
type TermKey = (GenericLIRCompileTimeTermType, GenericLIRCompileTimeTermKind);
type PropositionKey = (
    GenericLIRProtocolConstructorID,
    Vec<GenericLIRCompileTimeTermID>,
);
type WitnessKey = (
    GenericLIRProtocolPropositionID,
    GenericLIRImplementationReference,
    Vec<GenericLIRRequirementWitness>,
);

struct GenericShape {
    parameters: Vec<GenericParameterSignature>,
    written_parameter_count: usize,
    requirements: Vec<GenericConformanceRequirement>,
    inner: DeclRef,
}

fn generic_shape_from_signature(signature: &lace_sema::GenericSignature) -> GenericShape {
    GenericShape {
        parameters: signature.parameters().to_vec(),
        written_parameter_count: signature.written_parameter_count(),
        requirements: signature.requirements().to_vec(),
        inner: signature.inner_declaration(),
    }
}

/// Mutable state for one atomic semantic-to-LIR translation.
///
/// The fields deliberately fall into three groups. The output arenas accumulate
/// records owned by `owner`; `None` marks a reserved declaration-shaped slot
/// whose dependencies are not populated yet. The semantic-key maps preserve one
/// stable LIR identity per semantic declaration or occurrence. The structural
/// interning maps canonicalize values whose identity follows their complete
/// contents. None of this transient state becomes visible until the completed
/// graph crosses [`GenericLIRProgram`]'s validation boundary.
struct Lowerer<'program> {
    program: &'program CheckedProgram,
    owner: GenericLIRProgramID,
    empty: GenericLIRSubstitutionEnvironmentID,

    // Program-owned output arenas. Declaration-shaped arenas use reserved
    // `Option` slots; structural arenas are appended only after construction.
    modules: Vec<GenericLIRModule>,
    bindings: Vec<Option<GenericLIRBinding>>,
    declarations: Vec<Option<GenericLIRDeclaration>>,
    functions: Vec<Option<GenericLIRFunction>>,
    generics: Vec<Option<GenericLIRGeneric>>,
    binders: Vec<Option<GenericLIRBinder>>,
    requirements: Vec<Option<GenericLIRConformanceRequirement>>,
    protocol_requirements: Vec<Option<GenericLIRProtocolRequirement>>,
    terms: Vec<GenericLIRCompileTimeTerm>,
    environments: Vec<GenericLIRSubstitutionEnvironment>,
    constructors: Vec<Option<GenericLIRProtocolConstructor>>,
    propositions: Vec<GenericLIRProtocolProposition>,
    witnesses: Vec<GenericLIRConformanceWitness>,
    implementations: Vec<Option<GenericLIRImplementation>>,

    // Presentation facts needed downstream but intentionally not inferred from
    // every reachable function. Only direct, concrete module functions may own
    // the process-entry linkage symbol.
    direct_module_functions: HashSet<DeclContentID>,

    // Stable translations from semantic declaration identity to LIR identity,
    // plus insertion-order keys used by fixed-point population.
    binding_ids: HashMap<DeclBindingID, GenericLIRBindingID>,
    binding_keys: Vec<DeclBindingID>,
    declaration_ids: HashMap<DeclContentID, GenericLIRDeclarationID>,
    declaration_keys: Vec<DeclContentID>,
    function_ids: HashMap<DeclContentID, GenericLIRFunctionID>,
    function_keys: Vec<DeclContentID>,
    generic_ids: HashMap<DeclContentID, GenericLIRGenericID>,
    generic_keys: Vec<DeclContentID>,
    binder_ids: HashMap<DeclContentID, GenericLIRBinderID>,
    binder_keys: Vec<DeclContentID>,
    requirement_ids: HashMap<RequirementKey, GenericLIRConformanceRequirementID>,
    requirement_keys: Vec<RequirementKey>,
    protocol_requirement_ids: HashMap<DeclContentID, GenericLIRProtocolRequirementID>,
    protocol_requirement_keys: Vec<DeclContentID>,
    constructor_ids: HashMap<ProtocolConstructorID, GenericLIRProtocolConstructorID>,
    constructor_keys: Vec<ProtocolConstructorID>,
    implementation_ids: HashMap<DeclContentID, GenericLIRImplementationID>,
    implementation_keys: Vec<DeclContentID>,

    // Occurrence and structural interning tables. These make equal normalized
    // substitutions and evidence converge without consulting semantic state in
    // later phases.
    semantic_environments: HashMap<SubstitutionEnvironmentID, GenericLIRSubstitutionEnvironmentID>,
    term_ids: HashMap<TermKey, GenericLIRCompileTimeTermID>,
    environment_ids:
        HashMap<GenericLIRSubstitutionEnvironmentKind, GenericLIRSubstitutionEnvironmentID>,
    proposition_ids: HashMap<PropositionKey, GenericLIRProtocolPropositionID>,
    semantic_propositions: HashMap<ProtocolPropositionID, GenericLIRProtocolPropositionID>,
    witness_ids: HashMap<WitnessKey, GenericLIRConformanceWitnessID>,
    semantic_witnesses: HashMap<ConformanceWitnessID, GenericLIRConformanceWitnessID>,
}

impl<'program> Lowerer<'program> {
    fn new(program: &'program CheckedProgram) -> Self {
        let owner = GenericLIRProgram::fresh_id();
        let empty = GenericLIRSubstitutionEnvironmentID::new(owner, 0);
        let semantic_empty = program.compile_time_normalizer().empty_environment().base();
        let empty_kind = GenericLIRSubstitutionEnvironmentKind::Empty;
        Self {
            program,
            owner,
            empty,
            modules: Vec::new(),
            bindings: Vec::new(),
            declarations: Vec::new(),
            functions: Vec::new(),
            generics: Vec::new(),
            binders: Vec::new(),
            requirements: Vec::new(),
            protocol_requirements: Vec::new(),
            terms: Vec::new(),
            environments: vec![GenericLIRSubstitutionEnvironment {
                id: empty,
                kind: empty_kind.clone(),
            }],
            constructors: Vec::new(),
            propositions: Vec::new(),
            witnesses: Vec::new(),
            implementations: Vec::new(),
            direct_module_functions: HashSet::new(),
            binding_ids: HashMap::new(),
            binding_keys: Vec::new(),
            declaration_ids: HashMap::new(),
            declaration_keys: Vec::new(),
            function_ids: HashMap::new(),
            function_keys: Vec::new(),
            generic_ids: HashMap::new(),
            generic_keys: Vec::new(),
            binder_ids: HashMap::new(),
            binder_keys: Vec::new(),
            requirement_ids: HashMap::new(),
            requirement_keys: Vec::new(),
            protocol_requirement_ids: HashMap::new(),
            protocol_requirement_keys: Vec::new(),
            constructor_ids: HashMap::new(),
            constructor_keys: Vec::new(),
            implementation_ids: HashMap::new(),
            implementation_keys: Vec::new(),
            semantic_environments: HashMap::from([(semantic_empty, empty)]),
            term_ids: HashMap::new(),
            environment_ids: HashMap::from([(empty_kind, empty)]),
            proposition_ids: HashMap::new(),
            semantic_propositions: HashMap::new(),
            witness_ids: HashMap::new(),
            semantic_witnesses: HashMap::new(),
        }
    }

    fn lower(mut self) -> Result<GenericLIRProgram, LoweringError> {
        // These phases intentionally alternate graph discovery and population.
        // Structure exposed by a signature can reserve more structure, while a
        // body can reach new executable templates. Publication happens only
        // after both forms of discovery have reached a fixed point.
        self.preindex();
        self.discover_function_references()?;
        self.populate_structure();
        self.populate_functions()?;
        self.populate_structure();
        Ok(GenericLIRProgram::from_parts(
            self.owner,
            GenericLIRProgramParts {
                empty_environment: self.empty,
                modules: self.modules,
                bindings: complete(self.bindings, "binding"),
                declarations: complete(self.declarations, "declaration"),
                functions: complete(self.functions, "function"),
                generics: complete(self.generics, "generic"),
                binders: complete(self.binders, "binder"),
                conformance_requirements: complete(self.requirements, "conformance requirement"),
                protocol_requirements: complete(self.protocol_requirements, "protocol requirement"),
                terms: self.terms,
                environments: self.environments,
                protocol_constructors: complete(self.constructors, "protocol constructor"),
                protocol_propositions: self.propositions,
                conformance_witnesses: self.witnesses,
                implementations: complete(self.implementations, "implementation"),
            },
        ))
    }

    /// Source modules define presentation membership. Hidden and dependency
    /// declarations enter the same arenas only when checked identities reach them.
    fn preindex(&mut self) {
        for module in self.program.modules() {
            let id = GenericLIRModuleID::new(self.owner, self.modules.len());
            let mut bindings = Vec::new();
            for declaration in module.declarations() {
                let reference = hir_reference(declaration);
                if let HIRDeclaration::Function(function) = declaration {
                    let inserted = self
                        .direct_module_functions
                        .insert(function.declaration_content());
                    assert!(inserted, "a direct module function is preindexed once");
                }
                self.ensure_reference(reference);
                let binding = self.content(reference.content()).binding();
                let binding = self.ensure_binding(binding);
                if !bindings.contains(&binding) {
                    bindings.push(binding);
                }
                self.ensure_hir(declaration);
            }
            self.modules.push(GenericLIRModule {
                id,
                source_span: Some(module.span()),
                bindings,
            });
        }
        if let Some(prelude) = self.program.prelude() {
            for declaration in prelude.module().declarations() {
                self.ensure_hir(declaration);
            }
        }
        let implementations = self
            .program
            .declarations()
            .implementation_bindings()
            .to_vec();
        for binding in implementations {
            self.ensure_binding(binding);
        }
    }

    fn ensure_hir(&mut self, declaration: &HIRDeclaration) {
        self.ensure_reference(hir_reference(declaration));
        if let HIRDeclaration::Generic(generic) = declaration {
            self.ensure_hir(generic.inner_declaration());
        }
    }

    fn ensure_binding(&mut self, key: DeclBindingID) -> GenericLIRBindingID {
        if let Some(id) = self.binding_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRBindingID::new(self.owner, self.bindings.len());
        self.binding_ids.insert(key, id);
        self.binding_keys.push(key);
        self.bindings.push(None);
        let binding = self.binding(key).clone();
        if let DeclOrigin::Synthesized(origin) = binding.origin() {
            self.ensure_binding(origin.parent());
        }
        self.ensure_content(binding.outermost_content());
        id
    }

    fn ensure_reference(&mut self, key: DeclRef) -> GenericLIRDeclarationID {
        self.ensure_environment(key.substitutions());
        self.ensure_content(key.content())
    }

    fn ensure_content(&mut self, key: DeclContentID) -> GenericLIRDeclarationID {
        if let Some(id) = self.declaration_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRDeclarationID::new(self.owner, self.declarations.len());
        self.declaration_ids.insert(key, id);
        self.declaration_keys.push(key);
        self.declarations.push(None);
        let content = self.content(key).clone();
        self.ensure_binding(content.binding());
        if let Some(outer) = content.outer_content() {
            self.ensure_content(outer);
        }
        match content.kind() {
            DeclContentKind::Alias(_)
            | DeclContentKind::BuiltinType(_)
            | DeclContentKind::KernelIntrinsic(_) => {}
            DeclContentKind::Function(function) => {
                self.ensure_function(key);
                for binding in function.parameters() {
                    self.ensure_binding(*binding);
                }
            }
            DeclContentKind::FunctionParameter(parameter) => {
                self.ensure_content(parameter.function_content());
                if let Some(binding) = parameter.opaque_type_parameter() {
                    self.ensure_binding(binding);
                }
            }
            DeclContentKind::Generic(generic) => {
                self.ensure_generic(key);
                for binding in generic.parameters() {
                    self.ensure_binding(*binding);
                }
                self.ensure_content(generic.inner_content());
            }
            DeclContentKind::GenericParameter(parameter) => {
                self.ensure_binder(key);
                self.ensure_content(parameter.generic_content());
            }
            DeclContentKind::Protocol(protocol) => {
                self.ensure_binding(protocol.this_parameter());
                for binding in protocol.requirements() {
                    self.ensure_binding(*binding);
                }
                self.ensure_constructor_for_protocol(key);
            }
            DeclContentKind::FunctionRequirement(requirement) => {
                self.ensure_protocol_requirement(key);
                self.ensure_content(requirement.protocol_content());
                for binding in requirement.parameters() {
                    self.ensure_binding(*binding);
                }
            }
            DeclContentKind::FunctionRequirementParameter(parameter) => {
                self.ensure_content(parameter.requirement_content());
            }
            DeclContentKind::Implementation(implementation) => {
                self.ensure_implementation(key);
                for binding in implementation.direct_members() {
                    self.ensure_binding(*binding);
                }
            }
        }
        id
    }

    fn ensure_function(&mut self, key: DeclContentID) -> GenericLIRFunctionID {
        if let Some(id) = self.function_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRFunctionID::new(self.owner, self.functions.len());
        self.function_ids.insert(key, id);
        self.function_keys.push(key);
        self.functions.push(None);
        id
    }
    fn ensure_generic(&mut self, key: DeclContentID) -> GenericLIRGenericID {
        if let Some(id) = self.generic_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRGenericID::new(self.owner, self.generics.len());
        self.generic_ids.insert(key, id);
        self.generic_keys.push(key);
        self.generics.push(None);
        id
    }
    fn ensure_binder(&mut self, key: DeclContentID) -> GenericLIRBinderID {
        if let Some(id) = self.binder_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRBinderID::new(self.owner, self.binders.len());
        self.binder_ids.insert(key, id);
        self.binder_keys.push(key);
        self.binders.push(None);
        id
    }
    fn ensure_requirement(&mut self, key: RequirementKey) -> GenericLIRConformanceRequirementID {
        if let Some(id) = self.requirement_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRConformanceRequirementID::new(self.owner, self.requirements.len());
        self.requirement_ids.insert(key, id);
        self.requirement_keys.push(key);
        self.requirements.push(None);
        id
    }
    fn ensure_protocol_requirement(
        &mut self,
        key: DeclContentID,
    ) -> GenericLIRProtocolRequirementID {
        let exposed = self
            .binding(self.content(key).binding())
            .outermost_content();
        if let Some(id) = self.protocol_requirement_ids.get(&exposed).copied() {
            return id;
        }
        let id = GenericLIRProtocolRequirementID::new(self.owner, self.protocol_requirements.len());
        self.protocol_requirement_ids.insert(exposed, id);
        self.protocol_requirement_keys.push(exposed);
        self.protocol_requirements.push(None);
        id
    }
    fn ensure_implementation(&mut self, key: DeclContentID) -> GenericLIRImplementationID {
        if let Some(id) = self.implementation_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRImplementationID::new(self.owner, self.implementations.len());
        self.implementation_ids.insert(key, id);
        self.implementation_keys.push(key);
        self.implementations.push(None);
        id
    }

    fn ensure_constructor_for_protocol(
        &mut self,
        protocol: DeclContentID,
    ) -> GenericLIRProtocolConstructorID {
        let generic = self
            .content(protocol)
            .outer_content()
            .expect("protocol content has a generic wrapper");
        let reference = self.definition_reference(generic);
        let constructor = self
            .program
            .protocols()
            .constructor_for_declaration(reference)
            .expect("checked protocol content has a registered constructor");
        self.ensure_constructor(constructor)
    }

    fn ensure_constructor(
        &mut self,
        key: ProtocolConstructorID,
    ) -> GenericLIRProtocolConstructorID {
        if let Some(id) = self.constructor_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRProtocolConstructorID::new(self.owner, self.constructors.len());
        self.constructor_ids.insert(key, id);
        self.constructor_keys.push(key);
        self.constructors.push(None);
        let constructor = self
            .program
            .protocols()
            .constructor(key)
            .expect("constructor resolves")
            .clone();
        self.ensure_reference(constructor.declaration());
        for requirement in constructor.requirements() {
            self.ensure_content(*requirement);
        }
        id
    }

    /// Rebuilds a semantic frame parent-first and interns its complete tuple.
    /// Semantic construction already guarantees acyclicity; recursion strictly
    /// follows the earlier parent identity before allocating the child.
    fn ensure_environment(
        &mut self,
        key: SubstitutionEnvironmentID,
    ) -> GenericLIRSubstitutionEnvironmentID {
        if let Some(id) = self.semantic_environments.get(&key).copied() {
            return id;
        }
        let environment = self
            .program
            .declarations()
            .substitution_environment(key)
            .expect("checked reference environment resolves")
            .clone();
        let SubstitutionEnvironment::Frame {
            parent,
            generic,
            arguments,
            evidence,
        } = environment
        else {
            panic!("the unique empty environment is preindexed")
        };
        let parent_id = self.ensure_environment(parent);
        self.ensure_reference(generic);
        let generic_id = self.ensure_generic(generic.content());
        let generic_environment = self.ensure_environment(generic.substitutions());
        assert_eq!(
            generic_environment, parent_id,
            "a frame applies its generic under exactly its parent environment"
        );
        let shape = self.generic_shape(generic);
        assert_eq!(
            arguments.len(),
            shape.parameters.len(),
            "frame arguments exactly cover the generic telescope"
        );
        assert_eq!(
            evidence.len(),
            shape.requirements.len(),
            "frame evidence exactly covers generic requirements"
        );
        let arguments = self.lower_arguments_for_parameters(generic, &shape.parameters, &arguments);
        let evidence = evidence
            .iter()
            .copied()
            .map(|item| self.lower_evidence(item))
            .collect();
        let kind = GenericLIRSubstitutionEnvironmentKind::Frame {
            parent: parent_id,
            generic: GenericLIRGenericReference::new(generic_id, generic_environment),
            arguments,
            evidence,
        };
        let id = if let Some(id) = self.environment_ids.get(&kind).copied() {
            id
        } else {
            let id = GenericLIRSubstitutionEnvironmentID::new(self.owner, self.environments.len());
            self.environments.push(GenericLIRSubstitutionEnvironment {
                id,
                kind: kind.clone(),
            });
            self.environment_ids.insert(kind, id);
            id
        };
        self.semantic_environments.insert(key, id);
        id
    }

    /// Some signatures reveal declarations not present in executable HIR.
    /// Repeating arena filling to a fixed point keeps that discovery explicit.
    fn populate_structure(&mut self) {
        loop {
            self.populate_bindings();
            self.populate_declarations();
            self.populate_generics();
            self.populate_binders();
            self.populate_requirements();
            self.populate_constructors();
            self.populate_protocol_requirements();
            self.populate_implementations();
            if self.unpopulated() == 0 {
                break;
            }
        }
    }

    fn unpopulated(&self) -> usize {
        fn missing<T>(items: &[Option<T>]) -> usize {
            items.iter().filter(|item| item.is_none()).count()
        }
        missing(&self.bindings)
            + missing(&self.declarations)
            + missing(&self.generics)
            + missing(&self.binders)
            + missing(&self.requirements)
            + missing(&self.constructors)
            + missing(&self.protocol_requirements)
            + missing(&self.implementations)
    }

    fn populate_bindings(&mut self) {
        for (index, key) in self.binding_keys.clone().into_iter().enumerate() {
            if self.bindings[index].is_some() {
                continue;
            }
            let binding = self.binding(key).clone();
            let name = match binding.name() {
                DeclName::Named(name) => GenericLIRBindingName::Named {
                    text: name.text().to_owned(),
                    written_span: name.written_span(),
                },
                DeclName::Anonymous => GenericLIRBindingName::Anonymous,
            };
            let origin = match binding.origin() {
                DeclOrigin::Source(_) => GenericLIRBindingOrigin::Source {
                    declaration_span: self
                        .program
                        .declarations()
                        .declaration_span_for_binding(key)
                        .expect("source binding retains its declaration span"),
                },
                DeclOrigin::Prelude(_) => GenericLIRBindingOrigin::Prelude {
                    declaration_span: self
                        .program
                        .declarations()
                        .declaration_span_for_binding(key)
                        .expect("prelude binding retains its declaration span"),
                },
                DeclOrigin::Synthesized(origin) => GenericLIRBindingOrigin::Synthesized {
                    parent: self.ensure_binding(origin.parent()),
                    role: lower_synthesized_role(origin.role()),
                    diagnostic_anchor: origin.diagnostic_anchor(),
                },
                DeclOrigin::Kernel => GenericLIRBindingOrigin::Kernel,
            };
            self.bindings[index] = Some(GenericLIRBinding {
                id: GenericLIRBindingID::new(self.owner, index),
                name,
                origin,
                outermost_content: self.ensure_content(binding.outermost_content()),
            });
        }
    }

    fn populate_declarations(&mut self) {
        for (index, key) in self.declaration_keys.clone().into_iter().enumerate() {
            if self.declarations[index].is_some() {
                continue;
            }
            let content = self.content(key).clone();
            let kind = match content.kind() {
                DeclContentKind::Alias(_) => GenericLIRDeclarationKind::Alias,
                DeclContentKind::Function(_) => {
                    GenericLIRDeclarationKind::Function(self.ensure_function(key))
                }
                DeclContentKind::FunctionParameter(parameter) => {
                    GenericLIRDeclarationKind::FunctionParameter {
                        function: self.ensure_content(parameter.function_content()),
                        ordinal: parameter.ordinal(),
                        opaque_type_parameter: parameter
                            .opaque_type_parameter()
                            .map(|id| self.ensure_binding(id)),
                    }
                }
                DeclContentKind::Generic(_) => {
                    GenericLIRDeclarationKind::Generic(self.ensure_generic(key))
                }
                DeclContentKind::GenericParameter(_) => {
                    GenericLIRDeclarationKind::GenericParameter(self.ensure_binder(key))
                }
                DeclContentKind::Protocol(_) => {
                    GenericLIRDeclarationKind::Protocol(self.ensure_constructor_for_protocol(key))
                }
                DeclContentKind::FunctionRequirement(_) => {
                    GenericLIRDeclarationKind::FunctionRequirement(
                        self.ensure_protocol_requirement(key),
                    )
                }
                DeclContentKind::FunctionRequirementParameter(parameter) => {
                    GenericLIRDeclarationKind::FunctionRequirementParameter {
                        requirement: self.ensure_content(parameter.requirement_content()),
                        ordinal: parameter.ordinal(),
                    }
                }
                DeclContentKind::Implementation(_) => {
                    GenericLIRDeclarationKind::Implementation(self.ensure_implementation(key))
                }
                DeclContentKind::BuiltinType(builtin) => GenericLIRDeclarationKind::BuiltinType(
                    self.builtin_from_checked(builtin.checked_type()),
                ),
                DeclContentKind::KernelIntrinsic(intrinsic) => {
                    GenericLIRDeclarationKind::KernelIntrinsic(lower_kernel(intrinsic.intrinsic()))
                }
            };
            self.declarations[index] = Some(GenericLIRDeclaration {
                id: GenericLIRDeclarationID::new(self.owner, index),
                binding: self.ensure_binding(content.binding()),
                outer_content: content
                    .outer_content()
                    .map(|outer| self.ensure_content(outer)),
                kind,
            });
        }
    }

    fn populate_generics(&mut self) {
        for (index, key) in self.generic_keys.clone().into_iter().enumerate() {
            if self.generics[index].is_some() {
                continue;
            }
            let reference = self.definition_reference(key);
            let shape = self.generic_shape(reference);
            let binders = shape
                .parameters
                .iter()
                .map(|parameter| self.ensure_binder(parameter.declaration().content()))
                .collect();
            let requirements = shape
                .requirements
                .iter()
                .enumerate()
                .map(|(ordinal, requirement)| {
                    assert_eq!(requirement.reference().ordinal(), ordinal);
                    assert_eq!(requirement.reference().generic(), reference);
                    self.ensure_requirement((key, ordinal))
                })
                .collect();
            self.generics[index] = Some(GenericLIRGeneric {
                id: GenericLIRGenericID::new(self.owner, index),
                declaration: self.ensure_content(key),
                source_span: self.span_for_content(key),
                binders,
                written_parameter_count: shape.written_parameter_count,
                requirements,
                inner_declaration: self.ensure_reference(shape.inner),
            });
        }
    }

    fn populate_binders(&mut self) {
        for (index, key) in self.binder_keys.clone().into_iter().enumerate() {
            if self.binders[index].is_some() {
                continue;
            }
            let DeclContentKind::GenericParameter(parameter) = self.content(key).kind() else {
                unreachable!("binder arena keys generic parameters")
            };
            let parameter = *parameter;
            let generic_content = parameter.generic_content();
            let generic = self.definition_reference(generic_content);
            let shape = self.generic_shape(generic);
            let semantic = shape.parameters[parameter.ordinal()];
            assert_eq!(semantic.declaration().content(), key);
            let binding = self.content(key).binding();
            let presentation = match self.binding(binding).origin() {
                DeclOrigin::Synthesized(origin) => match origin.role() {
                    SynthesizedDeclRole::InterfaceThisParameter => {
                        GenericLIRBinderPresentation::InterfaceThis
                    }
                    SynthesizedDeclRole::ArgumentPositionSomeTypeParameter {
                        parameter_ordinal,
                    } => {
                        GenericLIRBinderPresentation::OpaqueFunctionParameter { parameter_ordinal }
                    }
                },
                _ => GenericLIRBinderPresentation::Written,
            };
            let normalization = self.normalization(generic.substitutions());
            let parameter_type = self.lower_checked_type(semantic.declared_type(), &normalization);
            self.binders[index] = Some(GenericLIRBinder {
                id: GenericLIRBinderID::new(self.owner, index),
                declaration: self.ensure_content(key),
                generic: self.ensure_generic(generic_content),
                parameter_type,
                presentation,
            });
        }
    }

    fn populate_requirements(&mut self) {
        for (index, (generic, ordinal)) in self.requirement_keys.clone().into_iter().enumerate() {
            if self.requirements[index].is_some() {
                continue;
            }
            let reference = self.definition_reference(generic);
            let signature = self
                .program
                .generic_signature(reference)
                .expect("requirement owner signature resolves");
            let requirement = signature.requirements()[ordinal].clone();
            self.requirements[index] = Some(GenericLIRConformanceRequirement {
                id: GenericLIRConformanceRequirementID::new(self.owner, index),
                generic: self.ensure_generic(generic),
                proposition: self.lower_proposition(requirement.proposition()),
                source_span: Some(requirement.source_span()),
            });
        }
    }

    fn populate_constructors(&mut self) {
        for (index, key) in self.constructor_keys.clone().into_iter().enumerate() {
            if self.constructors[index].is_some() {
                continue;
            }
            let constructor = self
                .program
                .protocols()
                .constructor(key)
                .expect("constructor arena key resolves")
                .clone();
            let signature = self.protocol_signature(key);
            assert_eq!(signature.parameters().len(), constructor.parameter_count());
            let DeclContentKind::Generic(generic) =
                self.content(constructor.declaration().content()).kind()
            else {
                panic!("a protocol constructor is introduced by generic content")
            };
            let protocol_content = generic.inner_content();
            let DeclContentKind::Protocol(protocol) = self.content(protocol_content).kind() else {
                panic!("registered protocol constructor wraps protocol content")
            };
            let this_content = self.binding(protocol.this_parameter()).outermost_content();
            assert_eq!(
                constructor.requirements().len(),
                protocol.requirements().len()
            );
            self.constructors[index] = Some(GenericLIRProtocolConstructor {
                id: GenericLIRProtocolConstructorID::new(self.owner, index),
                declaration: self.ensure_content(protocol_content),
                this_parameter: self.ensure_binder(this_content),
                requirements: constructor
                    .requirements()
                    .iter()
                    .map(|content| self.ensure_protocol_requirement(*content))
                    .collect(),
            });
        }
    }

    fn populate_protocol_requirements(&mut self) {
        for (index, key) in self
            .protocol_requirement_keys
            .clone()
            .into_iter()
            .enumerate()
        {
            if self.protocol_requirements[index].is_some() {
                continue;
            }
            let mut callable = key;
            loop {
                match self.content(callable).kind() {
                    DeclContentKind::Generic(generic) => callable = generic.inner_content(),
                    DeclContentKind::FunctionRequirement(_) => break,
                    _ => unreachable!(
                        "protocol requirement arena keys exposed callable requirement chains"
                    ),
                }
            }
            let DeclContentKind::FunctionRequirement(requirement) = self.content(callable).kind()
            else {
                unreachable!("the loop stops at callable requirement content")
            };
            let requirement = requirement.clone();
            let parameters = requirement
                .parameters()
                .iter()
                .map(|binding| {
                    let content = self.binding(*binding).outermost_content();
                    self.ensure_content(content)
                })
                .collect();
            self.protocol_requirements[index] = Some(GenericLIRProtocolRequirement {
                id: GenericLIRProtocolRequirementID::new(self.owner, index),
                exposed_declaration: self.ensure_content(key),
                declaration: self.ensure_content(callable),
                protocol: self.ensure_constructor_for_protocol(requirement.protocol_content()),
                parameters,
                source_span: self.span_for_content(key),
            });
        }
    }

    fn populate_implementations(&mut self) {
        for (index, key) in self.implementation_keys.clone().into_iter().enumerate() {
            if self.implementations[index].is_some() {
                continue;
            }
            let DeclContentKind::Implementation(implementation) = self.content(key).kind() else {
                unreachable!("implementation arena keys implementation content")
            };
            let implementation = implementation.clone();
            let direct_members = implementation
                .direct_members()
                .iter()
                .map(|binding| {
                    let content = self.binding(*binding).outermost_content();
                    self.ensure_content(content)
                })
                .collect();
            self.implementations[index] = Some(GenericLIRImplementation {
                id: GenericLIRImplementationID::new(self.owner, index),
                kind: match implementation.kind() {
                    ImplementationKind::Plain => GenericLIRImplementationKind::Plain,
                    ImplementationKind::Conformance => GenericLIRImplementationKind::Conformance,
                },
                declaration: self.ensure_content(key),
                direct_members,
            });
        }
    }

    fn populate_functions(&mut self) -> Result<(), LoweringError> {
        let linkage_stems = self.linkage_stems();
        let mut index = 0;
        while index < self.function_keys.len() {
            if self.functions[index].is_none() {
                let function = self
                    .program
                    .function_definition(self.function_keys[index])
                    .expect("preindexed callable template has a checked body")
                    .clone();
                self.functions[index] = Some(
                    self.lower_function(
                        GenericLIRFunctionID::new(self.owner, index),
                        &function,
                        linkage_stems
                            .get(&self.function_keys[index])
                            .expect("every preindexed function receives a linkage stem"),
                    )?,
                );
            }
            index += 1;
        }
        Ok(())
    }

    fn lower_function(
        &mut self,
        id: GenericLIRFunctionID,
        function: &HIRFunction,
        linkage_stem: &str,
    ) -> Result<GenericLIRFunction, LoweringError> {
        self.ensure_reference(function.declaration());
        let normalization = self.normalization(function.declaration().substitutions());
        let return_type = self.lower_checked_type(function.return_type(), &normalization);
        let declaration = self.ensure_content(function.declaration_content());
        let mut function_builder = GenericLIRFunctionBuilder::new(
            id,
            declaration,
            Some(function.span()),
            linkage_stem.to_owned(),
            return_type,
        );
        let mut parameter_values = HashMap::new();
        for parameter in function.parameters() {
            let declaration = self.ensure_reference(parameter.declaration());
            let type_ = self.lower_checked_type(parameter.checked_type(), &normalization);
            let value = function_builder
                .append_function_parameter(declaration, type_)
                .expect("runtime parameters precede generic LIR block allocation");
            assert!(parameter_values
                .insert(parameter.declaration(), value)
                .is_none());
        }
        let entry_block =
            function_builder.create_block(Some("entry".to_owned()), Some(function.body().span()));
        function_builder
            .select_entry_block(entry_block)
            .expect("the freshly allocated entry block is selected exactly once");
        let mut body = StraightLineFunctionBodyLowerer {
            function: id,
            function_builder,
            active_block: entry_block,
            semantic_function: function.declaration(),
            semantic_exit_target: function.exit_target(),
            normalization,
            parameter_values,
            local_values: HashMap::new(),
        };
        // Source statements remain intact in the body, while semantic checking
        // records reachable closing-brace completion separately. Lowering them
        // in that order preserves source execution and gives both explicit and
        // implicit returns the same checked-target validation.
        body.lower_block(function.body(), self)?;
        match function.completion() {
            HIRFunctionCompletion::ClosingBraceUnreachable => {}
            HIRFunctionCompletion::ImplicitUnitReturn(completion) => body.lower_return(
                completion.target(),
                completion.expression(),
                completion.span(),
                self,
            ),
        }
        Ok(body.seal_function())
    }

    fn linkage_stems(&self) -> HashMap<DeclContentID, String> {
        let functions = self
            .function_keys
            .iter()
            .map(|content| {
                (
                    *content,
                    self.program
                        .function_definition(*content)
                        .expect("preindexed function body resolves"),
                )
            })
            .collect::<Vec<_>>();
        let eligible_main = functions
            .iter()
            .filter(|(content, function)| {
                self.direct_module_functions.contains(content)
                    && function.name() == "main"
                    && function.parameters().is_empty()
                    && function.return_type() == self.program.types().int32()
            })
            .map(|(content, _)| *content)
            .collect::<Vec<_>>();
        let mut counts = HashMap::<&str, usize>::new();
        for (_, function) in &functions {
            *counts.entry(function.name()).or_default() += 1;
        }
        let mut ordinals = HashMap::<&str, usize>::new();
        functions
            .into_iter()
            .map(|(content, function)| {
                let ordinal = ordinals.entry(function.name()).or_default();
                let stem = if eligible_main.as_slice() == [content] {
                    "main".to_owned()
                } else if function.name() != "main" && counts[function.name()] == 1 {
                    function.name().to_owned()
                } else {
                    format!("{}.overload.{}", function.name(), *ordinal)
                };
                *ordinal += 1;
                (content, stem)
            })
            .collect()
    }

    // A generic-LIR type is itself a typed compile-time term. Concrete
    // universes stop classifier recursion through `UniverseSuccessor`.
    fn lower_checked_type(
        &mut self,
        checked: CheckedTypeTerm,
        environment: &NormalizationEnvironment,
    ) -> GenericLIRType {
        assert!(
            !checked.contains_error(),
            "poisoned checked types cannot enter generic LIR"
        );
        let normal = self
            .program
            .compile_time_normalizer()
            .normalize(checked.as_compile_time_term(), environment)
            .expect("checked type normalization succeeds");
        self.lower_normalized_type(&normal, checked, environment)
    }

    fn lower_normalized_type(
        &mut self,
        normal: &CompileTimeNormalForm,
        hint: CheckedTypeTerm,
        environment: &NormalizationEnvironment,
    ) -> GenericLIRType {
        if let CompileTimeNormalForm::Concrete(value) = normal {
            if let Some(type_id) = value.as_type_value() {
                return GenericLIRType::new(self.lower_type_value(type_id));
            }
        }
        let classifier = self
            .program
            .types()
            .most_specific_type_of(hint)
            .expect("checked type classifier resolves");
        let normal_classifier = self
            .program
            .compile_time_normalizer()
            .normalize(classifier.as_compile_time_term(), environment)
            .expect("checked type classifier normalizes");
        let classifier = self.lower_normalized_type(&normal_classifier, classifier, environment);
        GenericLIRType::new(self.lower_normal(normal, classifier))
    }

    fn lower_type_value(&mut self, id: TypeID) -> GenericLIRCompileTimeTermID {
        match self
            .program
            .types()
            .data(id)
            .expect("concrete type belongs to checked program")
        {
            TypeData::Error => panic!("poisoned type cannot enter generic LIR"),
            TypeData::Universe(level) => self.intern_term(
                GenericLIRCompileTimeTermType::UniverseSuccessor(level.value()),
                GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::Universe(
                    level.value(),
                )),
            ),
            TypeData::Builtin(builtin) => {
                let descriptor = match builtin {
                    BuiltinType::Type | BuiltinType::Protocol => {
                        GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                            self.universe_term(2),
                        ))
                    }
                    _ => GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                        self.builtin_term(GenericLIRBuiltinType::Type),
                    )),
                };
                self.intern_term(
                    descriptor,
                    GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
                        lower_builtin(builtin),
                    )),
                )
            }
            TypeData::ProtocolProposition(proposition) => {
                let proposition = self.lower_proposition(proposition);
                let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                    self.builtin_term(GenericLIRBuiltinType::Protocol),
                ));
                self.intern_term(
                    descriptor,
                    GenericLIRCompileTimeTermKind::Concrete(
                        GenericLIRConcreteValue::ProtocolProposition(proposition),
                    ),
                )
            }
            TypeData::RigidParameterType(reference) => {
                let reference = self.lower_binder_reference(reference);
                let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                    self.builtin_term(GenericLIRBuiltinType::Type),
                ));
                self.intern_term(descriptor, GenericLIRCompileTimeTermKind::Binder(reference))
            }
        }
    }

    fn universe_term(&mut self, level: u32) -> GenericLIRCompileTimeTermID {
        self.intern_term(
            GenericLIRCompileTimeTermType::UniverseSuccessor(level),
            GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::Universe(level)),
        )
    }

    fn builtin_term(&mut self, builtin: GenericLIRBuiltinType) -> GenericLIRCompileTimeTermID {
        let checked = match builtin {
            GenericLIRBuiltinType::Type => self.program.types().type_classifier(),
            GenericLIRBuiltinType::Protocol => self.program.types().protocol_classifier(),
            GenericLIRBuiltinType::Unit => self.program.types().unit(),
            GenericLIRBuiltinType::Bool => self.program.types().bool_type(),
            GenericLIRBuiltinType::Int => self.program.types().int(),
            GenericLIRBuiltinType::Int32 => self.program.types().int32(),
        };
        self.lower_type_value(checked.type_id())
    }

    fn builtin_from_checked(&self, checked: CheckedTypeTerm) -> GenericLIRBuiltinType {
        let TypeData::Builtin(builtin) = self
            .program
            .types()
            .data(checked.type_id())
            .expect("builtin declaration type resolves")
        else {
            panic!("builtin content denotes builtin type")
        };
        lower_builtin(builtin)
    }

    fn lower_normal(
        &mut self,
        normal: &CompileTimeNormalForm,
        expected_type: GenericLIRType,
    ) -> GenericLIRCompileTimeTermID {
        if let CompileTimeNormalForm::Concrete(value) = normal {
            if let Some(type_id) = value.as_type_value() {
                return self.lower_type_value(type_id);
            }
        }
        let kind = match normal {
            CompileTimeNormalForm::Concrete(value) => {
                GenericLIRCompileTimeTermKind::Concrete(self.lower_concrete(*value, expected_type))
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(reference)) => {
                GenericLIRCompileTimeTermKind::Binder(self.lower_binder_reference(*reference))
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                intrinsic,
                arguments,
            }) => GenericLIRCompileTimeTermKind::IntrinsicApplication {
                intrinsic: match intrinsic {
                    CompileTimeIntrinsic::IntegerAdd => GenericLIRCompileTimeIntrinsic::AddInteger,
                },
                arguments: arguments
                    .iter()
                    .map(|argument| self.lower_normal(argument, expected_type))
                    .collect(),
            },
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                declaration,
                arguments,
            }) => GenericLIRCompileTimeTermKind::Specialization {
                declaration: self.lower_declaration_reference(*declaration),
                arguments: self.lower_generic_arguments(*declaration, arguments),
            },
            CompileTimeNormalForm::Poisoned { .. } => {
                panic!("poisoned normal form cannot enter generic LIR")
            }
        };
        self.intern_term(GenericLIRCompileTimeTermType::Known(expected_type), kind)
    }

    fn lower_concrete(
        &mut self,
        value: ConcreteValue,
        expected_type: GenericLIRType,
    ) -> GenericLIRConcreteValue {
        assert!(
            value.as_type_value().is_none(),
            "concrete type values use the type lowering path"
        );
        if let Some((_, bit_width, value)) = value.as_signed_integer() {
            return GenericLIRConcreteValue::SignedInteger {
                type_: expected_type,
                bit_width,
                value,
            };
        }
        if let Some(constructor) = value.as_protocol_constructor() {
            return GenericLIRConcreteValue::ProtocolConstructor(
                self.ensure_constructor(constructor),
            );
        }
        if let Some(witness) = value.as_conformance_witness() {
            return GenericLIRConcreteValue::ConformanceWitness(self.lower_witness(witness));
        }
        unreachable!("semantic concrete values have exhaustive public projections")
    }

    fn intern_term(
        &mut self,
        type_descriptor: GenericLIRCompileTimeTermType,
        kind: GenericLIRCompileTimeTermKind,
    ) -> GenericLIRCompileTimeTermID {
        let key = (type_descriptor, kind);
        if let Some(id) = self.term_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRCompileTimeTermID::new(self.owner, self.terms.len());
        self.terms.push(GenericLIRCompileTimeTerm {
            id,
            type_descriptor,
            kind: key.1.clone(),
        });
        self.term_ids.insert(key, id);
        id
    }

    /// Argument types are interpreted left-to-right under a normalization
    /// overlay containing every earlier argument in the dependent telescope.
    fn lower_generic_arguments(
        &mut self,
        generic: DeclRef,
        arguments: &[CompileTimeNormalForm],
    ) -> Vec<GenericLIRCompileTimeTermID> {
        let shape = self.generic_shape(generic);
        self.lower_arguments_for_parameters(generic, &shape.parameters, arguments)
    }

    fn lower_arguments_for_parameters(
        &mut self,
        owner: DeclRef,
        parameters: &[lace_sema::GenericParameterSignature],
        arguments: &[CompileTimeNormalForm],
    ) -> Vec<GenericLIRCompileTimeTermID> {
        assert_eq!(arguments.len(), parameters.len());
        let mut normalization = self.normalization(owner.substitutions());
        let mut lowered = Vec::with_capacity(arguments.len());
        for (parameter, argument) in parameters.iter().zip(arguments) {
            let expected = self.lower_checked_type(parameter.declared_type(), &normalization);
            lowered.push(self.lower_normal(argument, expected));
            normalization =
                normalization.with_substitution(parameter.declaration(), argument.clone());
        }
        lowered
    }

    fn lower_binder_reference(&mut self, reference: DeclRef) -> GenericLIRBinderReference {
        self.ensure_reference(reference);
        GenericLIRBinderReference::new(
            self.ensure_binder(reference.content()),
            self.ensure_environment(reference.substitutions()),
        )
    }

    fn lower_declaration_reference(
        &mut self,
        reference: DeclRef,
    ) -> GenericLIRDeclarationReference {
        GenericLIRDeclarationReference::new(
            self.ensure_reference(reference),
            self.ensure_environment(reference.substitutions()),
        )
    }

    fn lower_evidence(&mut self, evidence: ConformanceEvidence) -> GenericLIREvidence {
        match evidence {
            ConformanceEvidence::Abstract(reference) => {
                let generic = reference.generic();
                self.ensure_reference(generic);
                let signature = self
                    .program
                    .generic_signature(generic)
                    .expect("abstract evidence owner signature resolves");
                assert!(reference.ordinal() < signature.requirements().len());
                GenericLIREvidence::Abstract(GenericLIRConformanceRequirementReference::new(
                    self.ensure_requirement((generic.content(), reference.ordinal())),
                    self.ensure_environment(generic.substitutions()),
                ))
            }
            ConformanceEvidence::Concrete(witness) => {
                GenericLIREvidence::Concrete(self.lower_witness(witness))
            }
        }
    }

    fn lower_proposition(&mut self, key: ProtocolPropositionID) -> GenericLIRProtocolPropositionID {
        if let Some(id) = self.semantic_propositions.get(&key).copied() {
            return id;
        }
        let proposition = self
            .program
            .protocols()
            .proposition(key)
            .expect("proposition resolves")
            .clone();
        let semantic_constructor = self
            .program
            .protocols()
            .constructor(proposition.constructor())
            .expect("proposition constructor resolves")
            .clone();
        assert_eq!(
            proposition.arguments().len(),
            semantic_constructor.parameter_count()
        );
        let constructor = self.ensure_constructor(proposition.constructor());
        let signature = self.protocol_signature(proposition.constructor()).clone();
        let arguments = self.lower_arguments_for_parameters(
            signature.declaration(),
            signature.parameters(),
            proposition.arguments(),
        );
        let structural = (constructor, arguments);
        let id = if let Some(id) = self.proposition_ids.get(&structural).copied() {
            id
        } else {
            let id = GenericLIRProtocolPropositionID::new(self.owner, self.propositions.len());
            self.propositions.push(GenericLIRProtocolProposition {
                id,
                constructor,
                arguments: structural.1.clone(),
            });
            self.proposition_ids.insert(structural, id);
            id
        };
        self.semantic_propositions.insert(key, id);
        id
    }

    fn lower_witness(&mut self, key: ConformanceWitnessID) -> GenericLIRConformanceWitnessID {
        if let Some(id) = self.semantic_witnesses.get(&key).copied() {
            return id;
        }
        let witness = self
            .program
            .protocols()
            .witness(key)
            .expect("witness resolves")
            .clone();
        let proposition_data = self
            .program
            .protocols()
            .proposition(witness.proposition())
            .expect("witness proposition resolves");
        let constructor = self
            .program
            .protocols()
            .constructor(proposition_data.constructor())
            .expect("witness constructor resolves");
        assert_eq!(
            witness.requirement_implementations().len(),
            constructor.requirements().len(),
            "a complete witness maps every constructor requirement exactly once"
        );
        for (mapping, required_content) in witness
            .requirement_implementations()
            .iter()
            .zip(constructor.requirements())
        {
            assert_eq!(
                mapping.requirement().content(),
                *required_content,
                "witness mappings preserve constructor requirement order without duplicates"
            );
        }
        let proposition = self.lower_proposition(witness.proposition());
        let declaration = witness.implementation();
        self.ensure_reference(declaration);
        let implementation = GenericLIRImplementationReference::new(
            self.ensure_implementation(declaration.content()),
            self.ensure_environment(declaration.substitutions()),
        );
        let requirements = witness
            .requirement_implementations()
            .iter()
            .copied()
            .map(|mapping| {
                GenericLIRRequirementWitness::new(
                    self.lower_declaration_reference(mapping.requirement()),
                    self.lower_requirement_implementation(mapping.implementation()),
                )
            })
            .collect::<Vec<_>>();
        let structural = (proposition, implementation, requirements);
        let id = if let Some(id) = self.witness_ids.get(&structural).copied() {
            id
        } else {
            let id = GenericLIRConformanceWitnessID::new(self.owner, self.witnesses.len());
            self.witnesses.push(GenericLIRConformanceWitness {
                id,
                proposition,
                implementation,
                requirements: structural.2.clone(),
            });
            self.witness_ids.insert(structural, id);
            id
        };
        self.semantic_witnesses.insert(key, id);
        id
    }

    fn lower_callable(&mut self, reference: DeclRef) -> GenericLIRCallableReference {
        self.ensure_reference(reference);
        let kind = self.content(reference.content()).kind().clone();
        match kind {
            DeclContentKind::Function(_) => {
                GenericLIRCallableReference::Function(GenericLIRFunctionReference::new(
                    self.ensure_function(reference.content()),
                    self.ensure_environment(reference.substitutions()),
                ))
            }
            DeclContentKind::KernelIntrinsic(intrinsic) => {
                GenericLIRCallableReference::KernelIntrinsic(lower_kernel(intrinsic.intrinsic()))
            }
            _ => panic!("checked executable selection denotes a function or kernel intrinsic"),
        }
    }

    /// Preserves a selected witness-table entry at its declaration boundary.
    ///
    /// Generic protocol requirements are satisfied by generic declaration
    /// wrappers, not by a function that can already be invoked. Runtime calls
    /// never take this path; their semantic callee is necessarily the inner
    /// function under a complete substitution environment.
    fn lower_requirement_implementation(
        &mut self,
        reference: DeclRef,
    ) -> GenericLIRRequirementImplementationReference {
        self.ensure_reference(reference);
        match self.content(reference.content()).kind().clone() {
            DeclContentKind::Function(_) => GenericLIRRequirementImplementationReference::Function(
                GenericLIRFunctionReference::new(
                    self.ensure_function(reference.content()),
                    self.ensure_environment(reference.substitutions()),
                ),
            ),
            DeclContentKind::Generic(_) => GenericLIRRequirementImplementationReference::Generic(
                GenericLIRGenericReference::new(
                    self.ensure_generic(reference.content()),
                    self.ensure_environment(reference.substitutions()),
                ),
            ),
            DeclContentKind::KernelIntrinsic(intrinsic) => {
                GenericLIRRequirementImplementationReference::KernelIntrinsic(lower_kernel(
                    intrinsic.intrinsic(),
                ))
            }
            _ => panic!("checked requirement implementation denotes executable content"),
        }
    }

    /// Protocol checking owns interface telescopes, while ordinary generic
    /// declarations own `GenericSignature` facts. This adapter preserves the
    /// shared LIR concept without requiring either semantic query to fabricate
    /// the other fact kind.
    fn generic_shape(&self, reference: DeclRef) -> GenericShape {
        if let Some(signature) = self.program.generic_signature(reference) {
            return generic_shape_from_signature(signature);
        }

        let DeclContentKind::Generic(generic) = self.content(reference.content()).kind() else {
            panic!("a generic LIR template starts from semantic generic content")
        };
        let inner = self
            .program
            .declarations()
            .select_content_under_substitutions(generic.inner_content(), reference.substitutions())
            .expect("generic inner content shares its wrapper environment");
        match self.content(inner.content()).kind() {
            DeclContentKind::Protocol(_) => {
                let constructor = self
                    .program
                    .protocols()
                    .constructor_for_declaration(reference)
                    .expect("checked protocol generic has a registered constructor");
                let signature = self.protocol_signature(constructor);
                let written_parameter_count = signature
                    .parameters()
                    .iter()
                    .filter(|parameter| {
                        !matches!(
                            self.binding(parameter.binding()).origin(),
                            DeclOrigin::Synthesized(_)
                        )
                    })
                    .count();
                GenericShape {
                    parameters: signature.parameters().to_vec(),
                    written_parameter_count,
                    requirements: Vec::new(),
                    inner,
                }
            }
            DeclContentKind::FunctionRequirement(requirement) => {
                let protocol_content = self.content(requirement.protocol_content());
                let protocol_generic = protocol_content
                    .outer_content()
                    .expect("a function requirement's protocol has a generic wrapper");
                let protocol_reference = self.definition_reference(protocol_generic);
                let constructor = self
                    .program
                    .protocols()
                    .constructor_for_declaration(protocol_reference)
                    .expect("a checked requirement's protocol constructor resolves");
                let local = self
                    .protocol_signature(constructor)
                    .requirements()
                    .iter()
                    .find_map(|requirement| {
                        let contract = requirement.contract();
                        (contract.exposed_declaration().content() == reference.content())
                            .then(|| contract.local_generic_signature())
                            .flatten()
                    })
                    .expect("a generic requirement retains its protocol-owned local telescope");
                generic_shape_from_signature(local)
            }
            _ => panic!(
                "generic templates without standalone signature facts are protocols or protocol requirements"
            ),
        }
    }

    /// Finds all executable dependencies before assigning any body instructions.
    /// The work list grows when a body references a prelude or implementation
    /// member, which preserves forward calls and gives linkage naming the whole
    /// reachable template set.
    fn discover_function_references(&mut self) -> Result<(), LoweringError> {
        let mut index = 0;
        while index < self.function_keys.len() {
            let function = self
                .program
                .function_definition(self.function_keys[index])
                .expect("preindexed function has checked HIR")
                .clone();
            self.discover_block(function.body())?;
            if let HIRFunctionCompletion::ImplicitUnitReturn(completion) = function.completion() {
                self.discover_expression(completion.expression());
            }
            index += 1;
        }
        Ok(())
    }

    /// Discovers the executable closure or rejects the first unsupported body shape.
    ///
    /// Discovery is a preflight over private builder state. Returning at a
    /// conditional prevents branch-local dependency traversal from being
    /// mistaken for support and ensures no partly populated generic-LIR
    /// program can escape this lowering request.
    fn discover_block(&mut self, block: &HIRBlock) -> Result<(), LoweringError> {
        for statement in block.statements() {
            match statement {
                HIRStatement::Expression(statement) => {
                    self.discover_expression(statement.expression())
                }
                HIRStatement::Binding(binding) => self.discover_expression(binding.initializer()),
                HIRStatement::Conditional(conditional) => {
                    return Err(LoweringError::conditional_statement(conditional.span()));
                }
                HIRStatement::Return(returned) => self.discover_expression(returned.expression()),
                HIRStatement::ScrapReference(scrap) => {
                    for body in scrap.definition_bodies() {
                        self.discover_block(body)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn discover_expression(&mut self, expression: &HIRExpression) {
        match expression {
            HIRExpression::Error(_)
            | HIRExpression::Unit(_)
            | HIRExpression::BooleanLiteral(_)
            | HIRExpression::IntegerLiteral(_)
            | HIRExpression::PlaceRead(_) => {}
            HIRExpression::ParameterReference(reference) => {
                self.ensure_reference(reference.declaration());
            }
            HIRExpression::Call(call) => {
                self.lower_callable(call.callee());
                for argument in call.arguments() {
                    self.discover_expression(argument);
                }
            }
            HIRExpression::Coercion(coercion) => {
                self.discover_expression(coercion.operand());
                if let TypeConvertibilityWitness::UserDefined(witness) = coercion.witness() {
                    self.lower_witness(witness.conformance_witness());
                    self.lower_requirement_implementation(
                        witness.requirement_implementation().implementation(),
                    );
                }
            }
        }
    }

    fn normalization(&self, environment: SubstitutionEnvironmentID) -> NormalizationEnvironment {
        self.program
            .compile_time_normalizer()
            .environment_for(environment)
            .expect("checked substitution environment belongs to this program")
    }

    fn protocol_signature(&self, constructor: ProtocolConstructorID) -> &ProtocolSignature {
        let record = self
            .program
            .semantic_database()
            .record(SemanticQuery::ProtocolSignature(constructor))
            .expect("checked protocol constructor retains its completed signature");
        let SemanticFact::ProtocolSignature(signature) = record.fact() else {
            unreachable!("a protocol-signature query stores its matching fact")
        };
        signature
    }

    /// Selects declaration metadata in its canonical definition environment.
    ///
    /// An occurrence can reach the same nested template through many enclosing
    /// applications. Those occurrence environments belong exclusively on LIR
    /// references and substitution frames: using the first one discovered to
    /// lower the template would make traversal order specialize its binders and
    /// signature. Semantic definition contracts use the unique empty
    /// environment—either as a standalone generic-signature key or as part of
    /// the owning protocol contract—and preserve lexically outer rigid binders
    /// inside their terms. That environment is therefore the stable context
    /// for all declaration-shaped metadata.
    fn definition_reference(&self, content: DeclContentID) -> DeclRef {
        let empty = self
            .program
            .compile_time_normalizer()
            .empty_environment()
            .base();
        self.program
            .declarations()
            .select_content_under_substitutions(content, empty)
            .expect("preindexed content belongs to this checked program")
    }
    fn binding(&self, id: DeclBindingID) -> &lace_sema::DeclBinding {
        self.program
            .declarations()
            .binding(id)
            .expect("preindexed binding resolves")
    }
    fn content(&self, id: DeclContentID) -> &lace_sema::DeclContent {
        self.program
            .declarations()
            .content(id)
            .expect("preindexed content resolves")
    }
    fn span_for_content(&self, content: DeclContentID) -> Option<Span> {
        self.program
            .declarations()
            .diagnostic_span_for_binding(self.content(content).binding())
    }
}

/// One immutable local's exact function-local SSA realization.
///
/// Checked HIR preserves a local as a place, while the current straight-line
/// generic LIR needs only the value that initialized that place. Retaining the
/// canonical stored type beside the value lets each read validate that it still
/// denotes the same checked place instead of trusting source spelling or LIR
/// type coincidence.
#[derive(Clone, Copy)]
struct LoweredLocalValue {
    value: GenericLIRValueID,
    stored_type: CheckedTypeTerm,
}

/// Lowers one checked function body into the current single generic-LIR block.
///
/// Runtime parameters and immutable local places both reuse exact SSA values by
/// stable semantic identity. A named binding evaluates its initializer before
/// publishing that value under its [`LocalBindingID`]; a later place read
/// returns the same value without a load, copy, allocation, or local-specific
/// instruction. Statement-scrap bodies recurse through this same lowerer, so
/// their effective sequential order shares one function-owned value map.
///
/// This map is deliberately a straight-line construction technique, not the
/// representation of Lace places in general. Structured lowering must fork
/// path-local environments and merge incoming values through generic-LIR block
/// parameters; it must not extend this one mutable map across divergent paths.
/// Mutable or addressable locals likewise require a representation chosen for
/// their place semantics rather than an accidental extension of SSA aliasing.
struct StraightLineFunctionBodyLowerer {
    function: GenericLIRFunctionID,
    function_builder: GenericLIRFunctionBuilder,
    active_block: GenericLIRBlockID,
    semantic_function: DeclRef,
    semantic_exit_target: HIRControlTransferTargetID,
    normalization: NormalizationEnvironment,
    parameter_values: HashMap<DeclRef, GenericLIRValueID>,
    local_values: HashMap<LocalBindingID, LoweredLocalValue>,
}

impl StraightLineFunctionBodyLowerer {
    fn lower_block(
        &mut self,
        block: &HIRBlock,
        lowerer: &mut Lowerer<'_>,
    ) -> Result<(), LoweringError> {
        for statement in block.statements() {
            self.lower_statement(statement, lowerer)?;
        }
        Ok(())
    }

    /// Lowers one straight-line statement or reports a structured CFG capability gap.
    ///
    /// Dependency discovery normally reports a conditional before this phase.
    /// Retaining the same fallible boundary here makes that ordering defensive,
    /// not correctness-critical: no caller can turn a future discovery change
    /// into a panic, a silently skipped branch, or one mutable local map shared
    /// across alternatives.
    fn lower_statement(
        &mut self,
        statement: &HIRStatement,
        lowerer: &mut Lowerer<'_>,
    ) -> Result<(), LoweringError> {
        assert!(
            !self
                .function_builder
                .block_is_terminated(self.active_block)
                .expect("the active block belongs to its function builder"),
            "checked HIR cannot contain a statement after a block terminator"
        );
        match statement {
            HIRStatement::Expression(statement) => {
                self.lower_expression(statement.expression(), lowerer);
            }
            HIRStatement::Binding(binding) => self.lower_binding(binding, lowerer),
            HIRStatement::Conditional(conditional) => {
                return Err(LoweringError::conditional_statement(conditional.span()));
            }
            HIRStatement::Return(returned) => self.lower_return(
                returned.target(),
                returned.expression(),
                returned.span(),
                lowerer,
            ),
            HIRStatement::ScrapReference(scrap) => {
                for body in scrap.definition_bodies() {
                    self.lower_block(body, lowerer)?;
                }
            }
        }
        Ok(())
    }

    /// Evaluates one initializer and publishes its named SSA alias, if any.
    ///
    /// Wildcards intentionally stop after evaluation: their representation
    /// cannot consume a local ordinal or leave an entry that a later place read
    /// could select. Named patterns validate the immutable-place facts supplied
    /// by semantic checking immediately before making the alias visible.
    fn lower_binding(&mut self, statement: &HIRBindingStatement, lowerer: &mut Lowerer<'_>) {
        let initializer = statement.initializer();
        let value = self.lower_expression(initializer, lowerer);
        match statement.pattern() {
            HIRBindingPattern::Named(binding) => {
                self.publish_local_value(binding, initializer, value)
            }
            HIRBindingPattern::Wildcard { .. } => {}
        }
    }

    /// Publishes the already-lowered initializer under its exact local identity.
    fn publish_local_value(
        &mut self,
        binding: &HIRLocalBinding,
        initializer: &HIRExpression,
        value: GenericLIRValueID,
    ) {
        assert_eq!(
            value.function(),
            self.function,
            "a local initializer produces a value owned by its lowered function"
        );
        assert_eq!(
            binding.id().owner(),
            self.semantic_function,
            "a checked local binding belongs to the function body that contains it"
        );
        assert!(
            binding.capabilities().is_readable() && !binding.capabilities().is_writable(),
            "the immutable local subset publishes a readable, non-writable place"
        );
        assert_eq!(
            binding.stored_type(),
            initializer.checked_type(),
            "a checked immutable binding stores its initializer's canonical type"
        );

        let previous = self.local_values.insert(
            binding.id(),
            LoweredLocalValue {
                value,
                stored_type: binding.stored_type(),
            },
        );
        assert!(
            previous.is_none(),
            "a local identity is published exactly once in its function body"
        );
    }

    /// Lowers one semantically resolved transfer to this function's exit.
    ///
    /// Semantic checking owns target resolution and whether the transfer is
    /// reachable. Lowering validates those checked facts before translating the
    /// already-contextualized operand into a value-bearing LIR terminator.
    fn lower_return(
        &mut self,
        target: HIRControlTransferTargetID,
        expression: &HIRExpression,
        span: Span,
        lowerer: &mut Lowerer<'_>,
    ) {
        assert_eq!(
            target, self.semantic_exit_target,
            "a checked return targets its enclosing function exit"
        );
        assert!(
            !self
                .function_builder
                .block_is_terminated(self.active_block)
                .expect("the active block belongs to its function builder"),
            "checked HIR cannot produce two terminators in one block"
        );

        let value = self.lower_expression(expression, lowerer);
        self.function_builder
            .terminate_block(
                self.active_block,
                Some(span),
                GenericLIRTerminatorKind::Return(value),
            )
            .expect("checked HIR produces one terminator per generic LIR block");
    }

    fn lower_expression(
        &mut self,
        expression: &HIRExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        match expression {
            HIRExpression::Error(_) => panic!("error HIR cannot enter generic LIR"),
            HIRExpression::Unit(unit) => self.lower_unit(unit, lowerer),
            HIRExpression::BooleanLiteral(literal) => self.lower_boolean(literal, lowerer),
            HIRExpression::IntegerLiteral(literal) => self.lower_integer(literal, lowerer),
            HIRExpression::PlaceRead(read) => self.lower_place_read(read),
            HIRExpression::ParameterReference(reference) => {
                self.lower_parameter(reference, lowerer)
            }
            HIRExpression::Coercion(coercion) => self.lower_coercion(coercion, lowerer),
            HIRExpression::Call(call) => {
                let environment = lowerer
                    .program
                    .declarations()
                    .substitution_environment(call.callee().substitutions())
                    .expect("checked call environment resolves");
                assert_eq!(
                    environment.evidence(),
                    call.evidence_arguments(),
                    "HIR call evidence equals its selected substitution-frame evidence"
                );
                let arguments = call
                    .arguments()
                    .iter()
                    .map(|argument| self.lower_expression(argument, lowerer))
                    .collect();
                self.emit_call(
                    lowerer.lower_callable(call.callee()),
                    arguments,
                    call.checked_type(),
                    call.span(),
                    lowerer,
                )
            }
        }
    }

    /// Reuses the SSA value previously published for one readable local place.
    fn lower_place_read(&self, read: &HIRPlaceReadExpression) -> GenericLIRValueID {
        assert!(
            read.place().capabilities().is_readable(),
            "a checked place-read expression denotes readable storage"
        );
        assert_eq!(
            read.checked_type(),
            read.place().stored_type(),
            "a checked place read has its place's exact stored type"
        );

        let HIRPlace::Local(place) = read.place();
        assert_eq!(
            place.binding().owner(),
            self.semantic_function,
            "a checked local read belongs to the function body that contains it"
        );
        let lowered = self
            .local_values
            .get(&place.binding())
            .expect("a checked local read follows its binding in effective statement order");
        assert_eq!(
            lowered.stored_type,
            place.stored_type(),
            "a checked local use preserves its binding's canonical stored type"
        );
        assert_eq!(
            lowered.value.function(),
            self.function,
            "a local read reuses a value owned by its lowered function"
        );
        lowered.value
    }

    /// Emits the singleton `Unit` value as an ordinary typed SSA definition.
    ///
    /// Semantic checking supplies the canonical checked type for explicit,
    /// bare-return, and implicit-completion Unit expressions. Preserving that
    /// type through this one path keeps lowering independent of how the source
    /// value was spelled and lets generic-LIR validation enforce the operation's
    /// Unit-type invariant at the publication boundary.
    fn lower_unit(
        &mut self,
        unit: &HIRUnitExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let result_type = lowerer.lower_checked_type(unit.checked_type(), &self.normalization);
        self.emit_instruction(
            result_type,
            Some(unit.span()),
            GenericLIRInstructionKind::UnitConstant,
        )
    }

    /// Emits one canonical Bool value as an ordinary typed SSA definition.
    ///
    /// Semantic checking has already fixed both the value and its canonical
    /// source type. Lowering preserves those facts directly; no name lookup or
    /// contextual literal rule remains at this phase boundary.
    fn lower_boolean(
        &mut self,
        literal: &HIRBooleanLiteralExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let result_type = lowerer.lower_checked_type(literal.checked_type(), &self.normalization);
        self.emit_instruction(
            result_type,
            Some(literal.span()),
            GenericLIRInstructionKind::BooleanConstant(literal.value()),
        )
    }

    fn lower_integer(
        &mut self,
        literal: &HIRIntegerLiteralExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let result_type = lowerer.lower_checked_type(literal.checked_type(), &self.normalization);
        self.emit_instruction(
            result_type,
            Some(literal.span()),
            GenericLIRInstructionKind::IntegerConstant(
                literal
                    .text()
                    .parse()
                    .expect("checked integer literal fits its semantic type"),
            ),
        )
    }

    fn lower_parameter(
        &mut self,
        reference: &HIRParameterReferenceExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        if let Some(value) = self.parameter_values.get(&reference.declaration()).copied() {
            return value;
        }
        assert!(
            matches!(
                lowerer.content(reference.declaration().content()).kind(),
                DeclContentKind::GenericParameter(_)
            ),
            "checked parameter reference denotes a runtime or compile-time parameter"
        );
        let normal = lowerer
            .program
            .compile_time_normalizer()
            .normalize(
                lace_sema::CompileTimeTerm::RigidParameter(reference.declaration()),
                &self.normalization,
            )
            .expect("checked generic parameter reference normalizes");
        let result_type = lowerer.lower_checked_type(reference.checked_type(), &self.normalization);
        let term = lowerer.lower_normal(&normal, result_type);
        self.emit_instruction(
            result_type,
            Some(reference.span()),
            GenericLIRInstructionKind::MaterializeCompileTimeTerm { term },
        )
    }

    fn lower_coercion(
        &mut self,
        coercion: &HIRCoercionExpression,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        match coercion.witness() {
            TypeConvertibilityWitness::Identity(_) | TypeConvertibilityWitness::TrueSubtype(_) => {
                self.lower_expression(coercion.operand(), lowerer)
            }
            TypeConvertibilityWitness::UserDefined(witness) => {
                let operand = self.lower_expression(coercion.operand(), lowerer);
                self.emit_call(
                    lowerer.lower_callable(witness.requirement_implementation().implementation()),
                    vec![operand],
                    witness.destination_type(),
                    coercion.span(),
                    lowerer,
                )
            }
        }
    }

    fn emit_call(
        &mut self,
        callable: GenericLIRCallableReference,
        arguments: Vec<GenericLIRValueID>,
        checked_type: CheckedTypeTerm,
        span: Span,
        lowerer: &mut Lowerer<'_>,
    ) -> GenericLIRValueID {
        let result_type = lowerer.lower_checked_type(checked_type, &self.normalization);
        self.emit_instruction(
            result_type,
            Some(span),
            GenericLIRInstructionKind::Call {
                callable,
                arguments,
            },
        )
    }

    /// Appends one instruction through the function-level value allocator.
    fn emit_instruction(
        &mut self,
        result_type: GenericLIRType,
        source_span: Option<Span>,
        kind: GenericLIRInstructionKind,
    ) -> GenericLIRValueID {
        self.function_builder
            .append_instruction(self.active_block, result_type, source_span, kind)
            .expect("checked HIR emits instructions before its block terminator")
    }

    /// Seals one function whose completion was proven by checked HIR.
    ///
    /// Genuine lowering-capability failures leave the function before this
    /// boundary. A missing terminator here is therefore an invalid checked-HIR
    /// contract, not a source diagnostic owned by lowering.
    fn seal_function(self) -> GenericLIRFunction {
        match self.function_builder.seal_function() {
            Ok(function) => function,
            Err(GenericLIRCFGConstructionError::UnterminatedBlock(block)) => {
                panic!("checked function completion must terminate generic LIR block {block:?}")
            }
            Err(error) => {
                panic!("checked function must produce a complete generic LIR CFG: {error:?}")
            }
        }
    }
}

fn hir_reference(declaration: &HIRDeclaration) -> DeclRef {
    match declaration {
        HIRDeclaration::Function(function) => function.declaration(),
        HIRDeclaration::Generic(generic) => generic.declaration(),
    }
}

fn lower_synthesized_role(role: SynthesizedDeclRole) -> GenericLIRSynthesizedBindingRole {
    match role {
        SynthesizedDeclRole::InterfaceThisParameter => {
            GenericLIRSynthesizedBindingRole::InterfaceThisParameter
        }
        SynthesizedDeclRole::ArgumentPositionSomeTypeParameter { parameter_ordinal } => {
            GenericLIRSynthesizedBindingRole::ArgumentPositionSomeTypeParameter {
                parameter_ordinal,
            }
        }
    }
}

fn lower_builtin(builtin: BuiltinType) -> GenericLIRBuiltinType {
    match builtin {
        BuiltinType::Bool => GenericLIRBuiltinType::Bool,
        BuiltinType::Int => GenericLIRBuiltinType::Int,
        BuiltinType::Int32 => GenericLIRBuiltinType::Int32,
        BuiltinType::Protocol => GenericLIRBuiltinType::Protocol,
        BuiltinType::Type => GenericLIRBuiltinType::Type,
        BuiltinType::Unit => GenericLIRBuiltinType::Unit,
    }
}

fn lower_kernel(intrinsic: KernelIntrinsic) -> GenericLIRKernelIntrinsic {
    match intrinsic {
        KernelIntrinsic::WidenInt32ToInt => GenericLIRKernelIntrinsic::WidenInt32ToInt,
    }
}

fn complete<T>(arena: Vec<Option<T>>, name: &str) -> Vec<T> {
    arena
        .into_iter()
        .map(|item| item.unwrap_or_else(|| panic!("every preindexed {name} is populated")))
        .collect()
}
