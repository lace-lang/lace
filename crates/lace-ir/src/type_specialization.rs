//! Private function materialization after specialization planning.
//!
//! Planning answers which template instances exist and closes every type under
//! each instance's substitutions. Materialization performs the deliberately
//! mechanical next step: it gives every planned function and runtime value a
//! fresh output-owned identity, retains the concrete evidence supplied by its
//! closed frames, copies the source body once, and replaces each source
//! callable reference with the exact edge chosen by the plan.
//!
//! This representation remains private until the monomorphic boundary is
//! sealed. Reachability planning has already proven runtime materializations
//! representable, so this phase emits ordinary constants and never carries a
//! symbolic compile-time operation into the executable instruction vocabulary.
//!
//! Generic LIR can already express multi-block control flow, but this private
//! representation does not yet own block identities, parameters, or branch
//! arguments. Materialization therefore admits only one return-terminated entry
//! block. Rejecting richer CFGs at this boundary prevents an apparently
//! successful specialization from silently discarding control-flow identity.

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};

use lace_source::Span;

use crate::{
    CanonicalRequirementImplementationReference, CanonicalSpecializationEnvironmentID,
    CanonicalSpecializationEnvironmentKind, CanonicalSpecializationTermID,
    CanonicalSpecializationTermKind, CanonicalSpecializationTermType, CanonicalSpecializationValue,
    CanonicalSpecializationWitnessID, GenericLIRCallableReference, GenericLIRCompileTimeIntrinsic,
    GenericLIRDeclarationID, GenericLIRFunction, GenericLIRFunctionID, GenericLIRInstructionKind,
    GenericLIRKernelIntrinsic, GenericLIRProgram, GenericLIRTerminatorKind, GenericLIRValueID,
    MonomorphizationPlan, PlannedCallable, PlannedFunctionInstanceID, PlannedFunctionOrigin,
    PlannedRuntimeMaterialization,
};

static NEXT_TYPE_SPECIALIZATION_DRAFT_ID: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct TypeSpecializationDraftID(u64);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedFunctionID {
    owner: TypeSpecializationDraftID,
    index: usize,
}

impl TypeSpecializedFunctionID {
    const fn new(owner: TypeSpecializationDraftID, index: usize) -> Self {
        Self { owner, index }
    }
}

/// A runtime value whose owner distinguishes separate instances of one template.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedValueID {
    function: TypeSpecializedFunctionID,
    index: usize,
}

impl TypeSpecializedValueID {
    const fn new(function: TypeSpecializedFunctionID, index: usize) -> Self {
        Self { function, index }
    }

    pub(crate) const fn index(self) -> usize {
        self.index
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedType(CanonicalSpecializationTermID);

impl TypeSpecializedType {
    pub(crate) const fn term(self) -> CanonicalSpecializationTermID {
        self.0
    }
}

pub(crate) struct TypeSpecializationDraft<'input> {
    id: TypeSpecializationDraftID,
    pub(crate) source: &'input GenericLIRProgram,
    pub(crate) plan: &'input MonomorphizationPlan,
    pub(crate) roots: Vec<TypeSpecializedFunctionID>,
    pub(crate) functions: Vec<TypeSpecializedFunction>,
}

impl TypeSpecializationDraft<'_> {
    pub(crate) fn function(
        &self,
        id: TypeSpecializedFunctionID,
    ) -> Option<&TypeSpecializedFunction> {
        (id.owner == self.id)
            .then(|| self.functions.get(id.index))
            .flatten()
    }
}

pub(crate) struct TypeSpecializedFunction {
    pub(crate) id: TypeSpecializedFunctionID,
    pub(crate) planned_instance: PlannedFunctionInstanceID,
    pub(crate) template: GenericLIRFunctionID,
    pub(crate) origin: PlannedFunctionOrigin,
    pub(crate) source_span: Option<Span>,
    pub(crate) linkage_name: String,
    /// Closed conformance facts supplied by the instance's generic frames.
    pub(crate) evidence: Vec<CanonicalSpecializationWitnessID>,
    pub(crate) parameters: Vec<TypeSpecializedParameter>,
    pub(crate) return_type: TypeSpecializedType,
    pub(crate) blocks: Vec<TypeSpecializedBlock>,
}

pub(crate) struct TypeSpecializedParameter {
    pub(crate) value: TypeSpecializedValueID,
    pub(crate) source_declaration: GenericLIRDeclarationID,
    pub(crate) type_: TypeSpecializedType,
}

pub(crate) struct TypeSpecializedBlock {
    pub(crate) name: String,
    pub(crate) source_span: Option<Span>,
    pub(crate) instructions: Vec<TypeSpecializedInstruction>,
    pub(crate) terminator: TypeSpecializedTerminator,
}

pub(crate) struct TypeSpecializedInstruction {
    pub(crate) result: TypeSpecializedValueID,
    pub(crate) result_type: TypeSpecializedType,
    pub(crate) source_span: Option<Span>,
    pub(crate) kind: TypeSpecializedInstructionKind,
}

/// One runtime operation with all compile-time types and values resolved.
pub(crate) enum TypeSpecializedInstructionKind {
    /// Materializes the payload-free singleton Unit value.
    UnitConstant,
    /// Materializes one of the two closed Bool values.
    BooleanConstant(bool),
    /// Materializes a closed signed integer value.
    IntegerConstant(i128),
    /// Invokes the exact target selected by specialization planning.
    Call {
        callable: TypeSpecializedCallable,
        arguments: Vec<TypeSpecializedValueID>,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedCallable {
    Function(TypeSpecializedFunctionID),
    KernelIntrinsic(GenericLIRKernelIntrinsic),
}

pub(crate) struct TypeSpecializedTerminator {
    pub(crate) source_span: Option<Span>,
    pub(crate) kind: TypeSpecializedTerminatorKind,
}

pub(crate) enum TypeSpecializedTerminatorKind {
    Return(TypeSpecializedValueID),
}

/// Copies all planned templates under their already-closed type facts.
pub(crate) fn materialize_type_specializations<'input>(
    source: &'input GenericLIRProgram,
    plan: &'input MonomorphizationPlan,
) -> TypeSpecializationDraft<'input> {
    let raw = NEXT_TYPE_SPECIALIZATION_DRAFT_ID
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
            next.checked_add(1)
        })
        .expect("type-specialization draft identity space exhausted");
    let id = TypeSpecializationDraftID(raw);
    let function_ids = plan
        .instances()
        .iter()
        .enumerate()
        .map(|(index, _)| TypeSpecializedFunctionID::new(id, index))
        .collect::<Vec<_>>();
    let roots = plan
        .roots()
        .iter()
        .map(|root| function_ids[root.index()])
        .collect();
    let mut linkage_names = HashSet::new();
    let functions = plan
        .instances()
        .iter()
        .map(|instance| {
            let function_id = function_ids[instance.id().index()];
            let function = source
                .function(instance.key().template())
                .expect("planned templates belong to the materialized generic LIR program");
            assert_function_fits_straight_line_specialization_boundary(function);
            let linkage_name = specialization_linkage_name(source, plan, instance.id());
            assert!(
                linkage_names.insert(linkage_name.clone()),
                "type-specialized function linkage names are globally unique"
            );
            let closure = instance.closure();
            assert_eq!(closure.parameter_types.len(), function.parameters().len());

            let mut values = InstanceValueMap::new(function_id, function.id());
            let parameters = function
                .parameters()
                .iter()
                .zip(&closure.parameter_types)
                .map(|(parameter, type_)| TypeSpecializedParameter {
                    value: values.define(parameter.value()),
                    source_declaration: parameter.declaration(),
                    type_: TypeSpecializedType(*type_),
                })
                .collect();
            let mut planned_call_index = 0;
            let blocks = function
                .blocks()
                .iter()
                .zip(&closure.blocks)
                .map(|(block, closed_block)| {
                    assert_eq!(block.instructions().len(), closed_block.instructions.len());
                    let instructions = block
                        .instructions()
                        .iter()
                        .zip(&closed_block.instructions)
                        .map(|(instruction, closed)| {
                            assert_eq!(closed.source_result, instruction.result());
                            let kind = match instruction.kind() {
                                GenericLIRInstructionKind::UnitConstant => {
                                    assert!(closed.materialization.is_none());
                                    TypeSpecializedInstructionKind::UnitConstant
                                }
                                GenericLIRInstructionKind::BooleanConstant(value) => {
                                    assert!(closed.materialization.is_none());
                                    TypeSpecializedInstructionKind::BooleanConstant(*value)
                                }
                                GenericLIRInstructionKind::IntegerConstant(value) => {
                                    assert!(closed.materialization.is_none());
                                    TypeSpecializedInstructionKind::IntegerConstant(*value)
                                }
                                GenericLIRInstructionKind::MaterializeCompileTimeTerm {
                                    ..
                                } => {
                                    let Some(PlannedRuntimeMaterialization::Int32 {
                                        value, ..
                                    }) = closed.materialization
                                    else {
                                        panic!(
                                            "readiness proves every materialization representable"
                                        )
                                    };
                                    TypeSpecializedInstructionKind::IntegerConstant(i128::from(
                                        value,
                                    ))
                                }
                                GenericLIRInstructionKind::Call {
                                    callable,
                                    arguments,
                                } => {
                                    assert!(closed.materialization.is_none());
                                    let planned_call = instance
                                        .calls()
                                        .get(planned_call_index)
                                        .expect("every source call has one planned edge");
                                    planned_call_index += 1;
                                    assert_eq!(planned_call.instruction(), instruction.result());
                                    let callable = match (callable, planned_call.target()) {
                                        (
                                            GenericLIRCallableReference::Function(_),
                                            PlannedCallable::Function(target),
                                        ) => TypeSpecializedCallable::Function(
                                            function_ids[target.index()],
                                        ),
                                        (
                                            GenericLIRCallableReference::KernelIntrinsic(source),
                                            PlannedCallable::KernelIntrinsic(planned),
                                        ) => {
                                            assert_eq!(*source, planned);
                                            TypeSpecializedCallable::KernelIntrinsic(planned)
                                        }
                                        _ => panic!(
                                            "planned callable kind matches its source instruction"
                                        ),
                                    };
                                    TypeSpecializedInstructionKind::Call {
                                        callable,
                                        arguments: arguments
                                            .iter()
                                            .map(|argument| values.use_value(*argument))
                                            .collect(),
                                    }
                                }
                            };
                            TypeSpecializedInstruction {
                                result: values.define(instruction.result()),
                                result_type: TypeSpecializedType(closed.result_type),
                                source_span: instruction.source_span(),
                                kind,
                            }
                        })
                        .collect();
                    let kind = match block.terminator().kind() {
                        GenericLIRTerminatorKind::Return(value) => {
                            TypeSpecializedTerminatorKind::Return(values.use_value(*value))
                        }
                        GenericLIRTerminatorKind::Branch(_)
                        | GenericLIRTerminatorKind::ConditionalBranch { .. } => unreachable!(
                            "the straight-line specialization boundary rejects generic CFG edges"
                        ),
                    };
                    TypeSpecializedBlock {
                        name: block.display_name().unwrap_or("block").to_owned(),
                        source_span: block.source_span(),
                        instructions,
                        terminator: TypeSpecializedTerminator {
                            source_span: block.terminator().source_span(),
                            kind,
                        },
                    }
                })
                .collect();
            assert_eq!(
                planned_call_index,
                instance.calls().len(),
                "every planned call edge is consumed once"
            );
            TypeSpecializedFunction {
                id: function_id,
                planned_instance: instance.id(),
                template: function.id(),
                origin: instance.origin(),
                source_span: function.source_span(),
                linkage_name,
                evidence: environment_evidence(plan, instance.key().environment()),
                parameters,
                return_type: TypeSpecializedType(closure.return_type),
                blocks,
            }
        })
        .collect();
    let draft = TypeSpecializationDraft {
        id,
        source,
        plan,
        roots,
        functions,
    };
    draft.assert_structural_invariants();
    draft
}

/// Asserts that one function fits the current straight-line specialization boundary.
///
/// Generic LIR already models complete control-flow graphs, while the current
/// type-specialized and monomorphic representations still model straight-line
/// bodies by presentation. Silently copying only block names and returns would
/// discard stable identities, block parameters, and branch arguments. Rejecting
/// nontrivial CFGs here makes that missing phase explicit until specialization
/// gains a one-to-one identity and edge translation.
fn assert_function_fits_straight_line_specialization_boundary(function: &GenericLIRFunction) {
    let [block] = function.blocks() else {
        panic!("type specialization currently requires one generic LIR block")
    };
    assert_eq!(
        function.entry_block_id(),
        block.id(),
        "type specialization currently requires its sole generic LIR block to be the entry"
    );
    assert!(
        block.parameters().is_empty(),
        "type specialization currently requires no generic LIR block parameters"
    );
    assert!(
        matches!(
            block.terminator().kind(),
            GenericLIRTerminatorKind::Return(_)
        ),
        "type specialization currently requires a return-only generic LIR terminator"
    );
}

struct InstanceValueMap {
    output_function: TypeSpecializedFunctionID,
    source_function: GenericLIRFunctionID,
    values: HashMap<GenericLIRValueID, TypeSpecializedValueID>,
}

impl InstanceValueMap {
    fn new(
        output_function: TypeSpecializedFunctionID,
        source_function: GenericLIRFunctionID,
    ) -> Self {
        Self {
            output_function,
            source_function,
            values: HashMap::new(),
        }
    }

    fn define(&mut self, source: GenericLIRValueID) -> TypeSpecializedValueID {
        assert_eq!(
            source.function(),
            self.source_function,
            "materialized values originate in the copied template"
        );
        let output = TypeSpecializedValueID::new(self.output_function, source.index());
        assert!(
            self.values.insert(source, output).is_none(),
            "a materialized SSA value is defined once"
        );
        output
    }

    fn use_value(&self, source: GenericLIRValueID) -> TypeSpecializedValueID {
        *self
            .values
            .get(&source)
            .expect("a source operand is defined before its materialized use")
    }
}

impl TypeSpecializationDraft<'_> {
    fn assert_structural_invariants(&self) {
        assert_eq!(self.plan.instances().len(), self.functions.len());
        for (index, function) in self.functions.iter().enumerate() {
            assert_eq!(function.id, TypeSpecializedFunctionID::new(self.id, index));
            assert_eq!(function.planned_instance.index(), index);
            let source_function = self
                .source
                .function(function.template)
                .expect("a draft function retains a source-owned template");
            let planned = self
                .plan
                .instance(function.planned_instance)
                .expect("a draft function retains its planned instance");
            assert_eq!(function.origin, planned.origin());
            assert_eq!(function.source_span, source_function.source_span());
            assert_eq!(
                function.evidence,
                environment_evidence(self.plan, planned.key().environment()),
                "a draft retains the exact closed evidence supplied to its instance"
            );
            assert_eq!(
                function.evidence,
                planned
                    .evidence()
                    .iter()
                    .map(|evidence| evidence.witness())
                    .collect::<Vec<_>>(),
                "planned dispatch tables and materialized evidence stay positionally aligned"
            );
            for witness in &function.evidence {
                self.plan
                    .witness(*witness)
                    .expect("draft evidence belongs to the specialization plan");
            }
            self.plan
                .term(function.return_type.term())
                .expect("a draft return type belongs to its specialization plan");
            assert_eq!(
                function.parameters.len(),
                source_function.parameters().len()
            );
            for (parameter, source_parameter) in
                function.parameters.iter().zip(source_function.parameters())
            {
                assert_eq!(parameter.value.function, function.id);
                assert_eq!(parameter.source_declaration, source_parameter.declaration());
                self.plan
                    .term(parameter.type_.term())
                    .expect("a draft parameter type belongs to its specialization plan");
            }
            assert_eq!(function.blocks.len(), source_function.blocks().len());
            for (block, source_block) in function.blocks.iter().zip(source_function.blocks()) {
                assert_eq!(block.source_span, source_block.source_span());
                assert_eq!(block.instructions.len(), source_block.instructions().len());
                for (instruction, source_instruction) in
                    block.instructions.iter().zip(source_block.instructions())
                {
                    assert_eq!(instruction.result.function, function.id);
                    assert_eq!(instruction.source_span, source_instruction.source_span());
                    self.plan
                        .term(instruction.result_type.term())
                        .expect("a draft result type belongs to its specialization plan");
                    match &instruction.kind {
                        TypeSpecializedInstructionKind::Call {
                            callable: TypeSpecializedCallable::Function(target),
                            arguments,
                        } => {
                            self.function(*target)
                                .expect("a draft call target belongs to the same draft");
                            assert!(arguments
                                .iter()
                                .all(|argument| argument.function == function.id));
                        }
                        TypeSpecializedInstructionKind::Call { arguments, .. } => {
                            assert!(arguments
                                .iter()
                                .all(|argument| argument.function == function.id))
                        }
                        TypeSpecializedInstructionKind::UnitConstant
                        | TypeSpecializedInstructionKind::BooleanConstant(_)
                        | TypeSpecializedInstructionKind::IntegerConstant(_) => {}
                    }
                }
                assert_eq!(
                    block.terminator.source_span,
                    source_block.terminator().source_span()
                );
            }
        }
        for root in &self.roots {
            self.function(*root)
                .expect("a draft root belongs to the same draft");
        }
    }
}

/// Flattens persistent frames into their outer-to-inner evidence order.
///
/// Environment interning stores frames from the current generic outward. A
/// materialized function instead records evidence in lexical telescope order,
/// matching how arguments and requirements are read in source.
fn environment_evidence(
    plan: &MonomorphizationPlan,
    environment: CanonicalSpecializationEnvironmentID,
) -> Vec<CanonicalSpecializationWitnessID> {
    let mut frames = Vec::new();
    let mut cursor = environment;
    loop {
        match plan
            .environment(cursor)
            .expect("a specialized function environment belongs to its plan")
            .kind()
        {
            CanonicalSpecializationEnvironmentKind::Empty => break,
            CanonicalSpecializationEnvironmentKind::Frame {
                parent, evidence, ..
            } => {
                frames.push(evidence.as_slice());
                cursor = *parent;
            }
        }
    }
    frames
        .into_iter()
        .rev()
        .flat_map(|evidence| evidence.iter().copied())
        .collect()
}

/// Produces a deterministic native symbol for one planned specialization.
fn specialization_linkage_name(
    source: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
    instance: PlannedFunctionInstanceID,
) -> String {
    let instance = plan
        .instance(instance)
        .expect("a linkage request names a planned instance");
    let function = source
        .function(instance.key().template())
        .expect("a planned template belongs to its generic LIR program");
    if instance.key().environment() == plan.empty_environment() {
        return function.linkage_stem().to_owned();
    }
    let mut encoder = LinkageEncoder {
        source,
        plan,
        active_witnesses: HashSet::new(),
    };
    format!(
        "{}.__lace_specialization_{}",
        function.linkage_stem(),
        encoder.environment(instance.key().environment())
    )
}

/// A length-delimited structural encoder; unlike a hash, it cannot silently
/// collapse distinct canonical keys and is stable across process owners.
struct LinkageEncoder<'input> {
    source: &'input GenericLIRProgram,
    plan: &'input MonomorphizationPlan,
    active_witnesses: HashSet<CanonicalSpecializationWitnessID>,
}

impl LinkageEncoder<'_> {
    fn environment(&mut self, id: CanonicalSpecializationEnvironmentID) -> String {
        let environment = self
            .plan
            .environment(id)
            .expect("a mangled environment belongs to its specialization plan");
        match environment.kind() {
            CanonicalSpecializationEnvironmentKind::Empty => "z".to_owned(),
            CanonicalSpecializationEnvironmentKind::Frame {
                parent,
                generic,
                arguments,
                evidence,
            } => fields(
                "f",
                [
                    self.environment(*parent),
                    self.generic_identity(*generic),
                    sequence(arguments.iter().map(|argument| self.term(*argument))),
                    sequence(evidence.iter().map(|witness| self.witness(*witness))),
                ],
            ),
        }
    }

    fn term(&mut self, id: CanonicalSpecializationTermID) -> String {
        let term = self
            .plan
            .term(id)
            .expect("a mangled term belongs to its specialization plan");
        let type_ = match term.type_descriptor() {
            CanonicalSpecializationTermType::Known(type_) => fields("k", [self.term(type_)]),
            CanonicalSpecializationTermType::UniverseSuccessor(level) => {
                fields("u", [level.to_string()])
            }
        };
        let kind = match term.kind() {
            CanonicalSpecializationTermKind::Concrete(value) => match value {
                CanonicalSpecializationValue::SignedInteger {
                    type_,
                    bit_width,
                    value,
                } => fields(
                    "i",
                    [
                        self.term(*type_),
                        bit_width.to_string(),
                        signed_digits(*value),
                    ],
                ),
                CanonicalSpecializationValue::BuiltinType(type_) => {
                    fields("b", [builtin_type_code(*type_).to_owned()])
                }
                CanonicalSpecializationValue::Universe(level) => fields("v", [level.to_string()]),
                CanonicalSpecializationValue::ProtocolConstructor(constructor) => {
                    fields("c", [self.protocol_identity(*constructor)])
                }
                CanonicalSpecializationValue::ProtocolProposition(proposition) => fields(
                    "p",
                    [
                        self.protocol_identity(proposition.constructor()),
                        sequence(
                            proposition
                                .arguments()
                                .iter()
                                .map(|argument| self.term(*argument)),
                        ),
                    ],
                ),
                CanonicalSpecializationValue::ConformanceWitness(witness) => self.witness(*witness),
            },
            CanonicalSpecializationTermKind::IntrinsicApplication {
                intrinsic: GenericLIRCompileTimeIntrinsic::AddInteger,
                arguments,
            } => fields(
                "a",
                [sequence(
                    arguments.iter().map(|argument| self.term(*argument)),
                )],
            ),
            CanonicalSpecializationTermKind::Specialization {
                declaration,
                environment,
                arguments,
            } => fields(
                "s",
                [
                    self.declaration_identity(*declaration),
                    self.environment(*environment),
                    sequence(arguments.iter().map(|argument| self.term(*argument))),
                ],
            ),
        };
        fields("t", [type_, kind])
    }

    fn witness(&mut self, id: CanonicalSpecializationWitnessID) -> String {
        let witness = self
            .plan
            .witness(id)
            .expect("mangled evidence belongs to its specialization plan");
        if !self.active_witnesses.insert(id) {
            return fields(
                "r",
                [self.implementation_identity(witness.implementation())],
            );
        }
        let proposition = fields(
            "p",
            [
                self.protocol_identity(witness.proposition().constructor()),
                sequence(
                    witness
                        .proposition()
                        .arguments()
                        .iter()
                        .map(|argument| self.term(*argument)),
                ),
            ],
        );
        let requirements = sequence(witness.requirements().iter().map(|mapping| {
            let requirement = mapping.requirement();
            let requirement = fields(
                "q",
                [
                    self.declaration_identity(requirement.declaration()),
                    self.environment(requirement.environment()),
                ],
            );
            let implementation = match mapping.implementation() {
                CanonicalRequirementImplementationReference::Function {
                    template,
                    environment,
                } => fields(
                    "h",
                    [
                        self.function_identity(template),
                        self.environment(environment),
                    ],
                ),
                CanonicalRequirementImplementationReference::Generic {
                    generic,
                    environment,
                } => fields(
                    "g",
                    [
                        self.generic_identity(generic),
                        self.environment(environment),
                    ],
                ),
                CanonicalRequirementImplementationReference::KernelIntrinsic(intrinsic) => {
                    fields("x", [kernel_intrinsic_code(intrinsic).to_owned()])
                }
            };
            fields("m", [requirement, implementation])
        }));
        let encoded = fields(
            "w",
            [
                proposition,
                self.implementation_identity(witness.implementation()),
                self.environment(witness.implementation_environment()),
                requirements,
            ],
        );
        assert!(self.active_witnesses.remove(&id));
        encoded
    }

    /// Names a function by its source-level linkage identity rather than by
    /// its position in the generic-LIR arena. The lowering pass already makes
    /// this stem unique among overloads, while declarations with other names
    /// cannot perturb it.
    fn function_identity(&self, id: GenericLIRFunctionID) -> String {
        let function = self
            .source
            .function(id)
            .expect("a mangled function belongs to its generic LIR program");
        fields("fn", [identifier_bytes(function.linkage_stem())])
    }

    fn generic_identity(&self, id: crate::GenericLIRGenericID) -> String {
        let generic = self
            .source
            .generic(id)
            .expect("a mangled generic belongs to its generic LIR program");
        fields(
            "ge",
            [
                self.binding_identity(generic.declaration()),
                self.declaration_identity(generic.inner_declaration()),
            ],
        )
    }

    fn protocol_identity(&self, id: crate::GenericLIRProtocolConstructorID) -> String {
        let protocol = self
            .source
            .protocol_constructor(id)
            .expect("a mangled protocol belongs to its generic LIR program");
        fields("pr", [self.binding_identity(protocol.declaration())])
    }

    fn implementation_identity(&self, id: crate::GenericLIRImplementationID) -> String {
        let implementation = self
            .source
            .implementation(id)
            .expect("mangled conformance evidence names a source implementation");
        fields(
            "im",
            [
                self.binding_identity(implementation.declaration()),
                sequence(
                    implementation
                        .direct_members()
                        .iter()
                        .map(|member| self.declaration_identity(*member)),
                ),
            ],
        )
    }

    /// Recovers the stable semantic coordinates appropriate to each content
    /// kind. Functions already own unique linkage stems; parameters and
    /// requirements are positions within stable owners; a generic wrapper is
    /// identified by the content it wraps. This avoids both raw arena order
    /// and the collisions that a bare binding name would admit for overloads.
    fn declaration_identity(&self, id: GenericLIRDeclarationID) -> String {
        let declaration = self
            .source
            .declaration(id)
            .expect("a mangled declaration belongs to its generic LIR program");
        let identity = match declaration.kind() {
            crate::GenericLIRDeclarationKind::Alias => fields("alias", [self.binding_identity(id)]),
            crate::GenericLIRDeclarationKind::Function(function) => {
                self.function_identity(function)
            }
            crate::GenericLIRDeclarationKind::FunctionParameter {
                function, ordinal, ..
            } => fields(
                "fp",
                [self.declaration_identity(function), ordinal.to_string()],
            ),
            crate::GenericLIRDeclarationKind::Generic(generic) => self.generic_identity(generic),
            crate::GenericLIRDeclarationKind::GenericParameter(binder) => {
                let binder = self
                    .source
                    .binder(binder)
                    .expect("a mangled generic parameter resolves its binder");
                let generic = self
                    .source
                    .generic(binder.generic())
                    .expect("a mangled binder resolves its generic owner");
                let ordinal = generic
                    .binders()
                    .iter()
                    .position(|candidate| *candidate == binder.id())
                    .expect("a generic owns each of its binders");
                fields(
                    "gp",
                    [self.generic_identity(generic.id()), ordinal.to_string()],
                )
            }
            crate::GenericLIRDeclarationKind::Protocol(protocol) => {
                self.protocol_identity(protocol)
            }
            crate::GenericLIRDeclarationKind::FunctionRequirement(requirement) => {
                let requirement = self
                    .source
                    .protocol_requirement(requirement)
                    .expect("a mangled requirement resolves");
                let protocol = self
                    .source
                    .protocol_constructor(requirement.protocol())
                    .expect("a mangled requirement resolves its protocol");
                let ordinal = protocol
                    .requirements()
                    .iter()
                    .position(|candidate| *candidate == requirement.id())
                    .expect("a protocol owns each of its requirements");
                fields(
                    "rq",
                    [
                        self.protocol_identity(protocol.id()),
                        ordinal.to_string(),
                        self.binding_identity(id),
                    ],
                )
            }
            crate::GenericLIRDeclarationKind::FunctionRequirementParameter {
                requirement,
                ordinal,
            } => fields(
                "rp",
                [self.declaration_identity(requirement), ordinal.to_string()],
            ),
            crate::GenericLIRDeclarationKind::Implementation(implementation) => {
                self.implementation_identity(implementation)
            }
            crate::GenericLIRDeclarationKind::BuiltinType(type_) => {
                fields("bt", [builtin_type_code(type_).to_owned()])
            }
            crate::GenericLIRDeclarationKind::KernelIntrinsic(intrinsic) => {
                fields("ki", [kernel_intrinsic_code(intrinsic).to_owned()])
            }
        };
        fields("de", [identity])
    }

    fn binding_identity(&self, declaration: GenericLIRDeclarationID) -> String {
        let declaration = self
            .source
            .declaration(declaration)
            .expect("a mangled declaration belongs to its generic LIR program");
        let binding = self
            .source
            .binding(declaration.binding())
            .expect("a mangled declaration's logical binding resolves");
        binding
            .name()
            .text()
            .map(identifier_bytes)
            .map(|name| fields("named", [name]))
            .unwrap_or_else(|| "anonymous".to_owned())
    }
}

/// Encodes arbitrary source identifiers into the linkage-safe ASCII alphabet.
fn identifier_bytes(identifier: &str) -> String {
    identifier
        .as_bytes()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

fn fields<const N: usize>(tag: &str, values: [String; N]) -> String {
    let mut output = tag.to_owned();
    for value in values {
        output.push_str(&value.len().to_string());
        output.push('_');
        output.push_str(&value);
    }
    output
}

fn sequence(values: impl IntoIterator<Item = String>) -> String {
    let values = values.into_iter().collect::<Vec<_>>();
    fields(
        "l",
        [
            values.len().to_string(),
            values
                .into_iter()
                .map(|value| fields("e", [value]))
                .collect(),
        ],
    )
}

fn signed_digits(value: i128) -> String {
    let value = value.to_string();
    value
        .strip_prefix('-')
        .map_or_else(|| format!("p{value}"), |digits| format!("n{digits}"))
}

fn builtin_type_code(type_: crate::GenericLIRBuiltinType) -> &'static str {
    match type_ {
        crate::GenericLIRBuiltinType::Bool => "bool",
        crate::GenericLIRBuiltinType::Int => "int",
        crate::GenericLIRBuiltinType::Int32 => "int32",
        crate::GenericLIRBuiltinType::Protocol => "protocol",
        crate::GenericLIRBuiltinType::Type => "type",
        crate::GenericLIRBuiltinType::Unit => "unit",
    }
}

fn kernel_intrinsic_code(intrinsic: GenericLIRKernelIntrinsic) -> &'static str {
    match intrinsic {
        GenericLIRKernelIntrinsic::WidenInt32ToInt => "widen_int32_to_int",
    }
}

#[cfg(test)]
mod tests {
    use lace_literate::TokenRange;
    use lace_source::{BytePosition, SourceManager};
    use lace_syntax::ModuleSyntax;

    use super::*;
    use crate::plan_monomorphic_specializations;

    #[test]
    fn values_and_calls_are_rehomed_under_their_exact_output_instances() {
        let program = lower(
            "func identity<T>(value: T) -> T { return value }\n\
             func caller(value: Int32) -> Int32 { return identity(value) }\n",
        );
        let plan = plan_monomorphic_specializations(&program).expect("the fixture should plan");
        let draft = materialize_type_specializations(&program, &plan);
        let identity = function_named(&draft, "identity");
        let caller = function_named(&draft, "caller");
        let [identity_parameter] = identity.parameters.as_slice() else {
            panic!("identity should retain one instance-owned parameter")
        };
        let [caller_parameter] = caller.parameters.as_slice() else {
            panic!("caller should retain one instance-owned parameter")
        };
        let [instruction] = caller.blocks[0].instructions.as_slice() else {
            panic!("caller should retain its one call")
        };
        let TypeSpecializedInstructionKind::Call {
            callable: TypeSpecializedCallable::Function(target),
            arguments,
        } = &instruction.kind
        else {
            panic!("caller's instruction should target a materialized function")
        };

        assert_eq!(*target, identity.id);
        assert_eq!(arguments, &[caller_parameter.value]);
        assert_ne!(
            identity_parameter.value.function,
            caller_parameter.value.function
        );
        let TypeSpecializedTerminatorKind::Return(returned) = caller.blocks[0].terminator.kind;
        assert_eq!(returned, instruction.result);
    }

    #[test]
    fn function_handles_from_an_independent_draft_do_not_alias() {
        let first_program = lower("func main() -> Int32 { return 0 }\n");
        let first_plan = plan_monomorphic_specializations(&first_program)
            .expect("the first fixture should plan");
        let first = materialize_type_specializations(&first_program, &first_plan);
        let second_program = lower("func main() -> Int32 { return 0 }\n");
        let second_plan = plan_monomorphic_specializations(&second_program)
            .expect("the second fixture should plan");
        let second = materialize_type_specializations(&second_program, &second_plan);

        assert!(first.function(second.functions[0].id).is_none());
        assert!(second.function(first.functions[0].id).is_none());
    }

    #[test]
    fn overloaded_generic_declarations_have_distinct_structural_identities() {
        let program = lower(
            "func pick<T>(value: T) -> T { return value }\n\
             func pick<T>(first: T, second: T) -> T { return first }\n\
             func one(value: Int32) -> Int32 { return pick(value) }\n\
             func two(first: Int32, second: Int32) -> Int32 { return pick(first, second) }\n",
        );
        let plan = plan_monomorphic_specializations(&program).expect("the fixture should plan");
        let pick_generics = program
            .declarations()
            .iter()
            .filter_map(|declaration| {
                let crate::GenericLIRDeclarationKind::Generic(generic) = declaration.kind() else {
                    return None;
                };
                program
                    .binding(declaration.binding())
                    .and_then(|binding| binding.name().text())
                    .filter(|name| *name == "pick")
                    .map(|_| generic)
            })
            .collect::<Vec<_>>();
        let [first, second] = pick_generics.as_slice() else {
            panic!("the fixture should contain two `pick` generic declarations")
        };
        let encoder = LinkageEncoder {
            source: &program,
            plan: &plan,
            active_witnesses: HashSet::new(),
        };

        assert_ne!(
            encoder.generic_identity(*first),
            encoder.generic_identity(*second),
            "overloaded generics must not collapse to their shared binding text"
        );
    }

    fn function_named<'draft, 'input>(
        draft: &'draft TypeSpecializationDraft<'input>,
        name: &str,
    ) -> &'draft TypeSpecializedFunction {
        draft
            .functions
            .iter()
            .find(|function| {
                let template = draft
                    .source
                    .function(function.template)
                    .expect("a draft template should resolve");
                let declaration = draft
                    .source
                    .declaration(template.declaration())
                    .expect("a function declaration should resolve");
                draft
                    .source
                    .binding(declaration.binding())
                    .and_then(|binding| binding.name().text())
                    == Some(name)
            })
            .unwrap_or_else(|| panic!("draft should contain `{name}`"))
    }

    fn lower(text: &str) -> GenericLIRProgram {
        let module = parse_module(text);
        let checked = lace_sema::check_module(&module)
            .expect("the type-specialization unit fixture should check");
        crate::lower_checked_program(&checked)
            .expect("the checked type-specialization fixture should lower")
    }

    fn parse_module(text: &str) -> ModuleSyntax {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("type-specialization-unit.lace", text);
        let source = sources.source(source_id).expect("test source should exist");
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the whole source should form a valid span");
        let lexed =
            lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
        let chunks = lace_literate::chunk_code_block(&lexed);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
        lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
    }
}
