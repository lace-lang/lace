//! Reachability and canonical-key planning for native monomorphization.
//!
//! Generic LIR is intentionally symbolic: one template body can mention its
//! binders and abstract protocol evidence.  Native code generation, by
//! contrast, needs a finite graph in which every such mention has been closed
//! by a concrete caller.  This module is the boundary between those two views.
//!
//! Planning does not clone executable bodies. It discovers reachable
//! template/environment pairs, normalizes the compile-time facts that make up
//! their keys, and records exact call edges. Closing runtime types also reserves
//! exact nominal instances. A separate worklist closes their ordered stored
//! fields and transitively discovers every contained nominal type, without
//! copying unused generic-LIR definitions. Nominal keys contain the canonical
//! closed type as well as the source definition so later generic stored types
//! can produce several instances without replacing the downstream model.
//!
//! The plan closes the type of every runtime definition, including block
//! parameters, while retaining the source block and value identities that
//! align those facts with generic LIR. The resulting graph lets materialization
//! copy nominal definitions and control flow mechanically without depending on
//! presentation order or repeating substitution closure.
//!
//! Reachability discovery precedes runtime-type closure. It follows ordinary
//! calls and selected evidence edges while inventorying unsupported bodyless
//! calls in generic-LIR evaluation order. Direct source calls contribute a
//! complete capability-diagnostic batch. A bodyless callable selected through
//! a protocol witness instead stops when its exact positional requirement
//! target becomes reachable. Both paths diagnose before target representation
//! closure or publication of any part of a plan.
//! Branch arguments need no redundant type record: each argument names a
//! definition whose closed type is already recorded in the same function
//! closure, while the destination parameter records the required closed type.

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_target::TargetDescription;

use crate::{
    GenericLIRBinderID, GenericLIRBlockID, GenericLIRBuiltinType, GenericLIRCallableReference,
    GenericLIRCompileTimeIntrinsic, GenericLIRCompileTimeTermID, GenericLIRCompileTimeTermKind,
    GenericLIRCompileTimeTermType, GenericLIRConcreteValue, GenericLIRConformanceRequirementID,
    GenericLIRConformanceWitnessID, GenericLIRDeclarationID, GenericLIRDeclarationKind,
    GenericLIREvidence, GenericLIRFieldID, GenericLIRForeignFunctionDeclarationID,
    GenericLIRFunctionID, GenericLIRGenericID, GenericLIRImplementationID,
    GenericLIRInstructionKind, GenericLIRKernelIntrinsic, GenericLIRProgram,
    GenericLIRProtocolConstructorID, GenericLIRRequirementImplementationReference,
    GenericLIRStructID, GenericLIRSubstitutionEnvironmentID, GenericLIRSubstitutionEnvironmentKind,
    GenericLIRTargetOperationDeclarationID, GenericLIRValueID, LIRCallableEffects,
    MonomorphizationPlanningError,
};

static NEXT_MONOMORPHIZATION_PLAN_ID: AtomicU64 = AtomicU64::new(1);

/// Identifies the arena that owns all handles in one monomorphization plan.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct MonomorphizationPlanID(u64);

macro_rules! define_plan_id {
    ($(#[$attribute:meta])* $name:ident) => {
        $(#[$attribute])*
        #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
        pub struct $name {
            owner: MonomorphizationPlanID,
            index: usize,
        }

        impl $name {
            const fn new(owner: MonomorphizationPlanID, index: usize) -> Self {
                Self { owner, index }
            }

            /// Returns the stable arena index within the owning plan.
            pub const fn index(self) -> usize {
                self.index
            }
        }
    };
}

define_plan_id!(
    /// Identifies one reachable concrete function instance.
    PlannedFunctionInstanceID
);
define_plan_id!(
    /// Identifies one closed nominal struct instance required by native code.
    PlannedStructInstanceID
);
define_plan_id!(
    /// Identifies one closed and structurally interned compile-time term.
    CanonicalSpecializationTermID
);
define_plan_id!(
    /// Identifies one closed frame chain used in a specialization key.
    CanonicalSpecializationEnvironmentID
);
define_plan_id!(
    /// Identifies one closed and structurally interned conformance witness.
    CanonicalSpecializationWitnessID
);

/// A template together with all concrete substitutions in force at one use.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicSpecializationKey {
    template: GenericLIRFunctionID,
    environment: CanonicalSpecializationEnvironmentID,
}

impl MonomorphicSpecializationKey {
    /// Returns the generic LIR function whose body will be materialized.
    pub const fn template(self) -> GenericLIRFunctionID {
        self.template
    }

    /// Returns the canonical closed substitutions that distinguish the instance.
    pub const fn environment(self) -> CanonicalSpecializationEnvironmentID {
        self.environment
    }
}

/// Why a function instance first became reachable.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlannedFunctionOrigin {
    /// An ordinary top-level user function begins native reachability.
    Root {
        module: crate::GenericLIRModuleID,
        binding: crate::GenericLIRBindingID,
        source_span: Option<Span>,
    },
    /// A call in an already reachable instance requested this specialization.
    Call {
        caller: PlannedFunctionInstanceID,
        instruction: GenericLIRValueID,
        source_span: Option<Span>,
    },
    /// A concrete witness table made this requirement implementation reachable.
    Evidence {
        consumer: PlannedFunctionInstanceID,
        witness: CanonicalSpecializationWitnessID,
        source_span: Option<Span>,
    },
}

/// A callable selected for one call in the reachable graph.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlannedCallable {
    Function(PlannedFunctionInstanceID),
    KernelIntrinsic(GenericLIRKernelIntrinsic),
}

/// One call edge retained in source instruction order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PlannedCall {
    instruction: GenericLIRValueID,
    target: PlannedCallable,
}

/// One closed conformance table retained for static requirement dispatch.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlannedConformanceEvidence {
    witness: CanonicalSpecializationWitnessID,
    requirement_targets: Vec<PlannedCallable>,
}

impl PlannedConformanceEvidence {
    /// Returns the canonical closed witness that owns this requirement table.
    pub const fn witness(&self) -> CanonicalSpecializationWitnessID {
        self.witness
    }

    /// Returns targets in protocol requirement declaration order.
    pub fn requirement_targets(&self) -> &[PlannedCallable] {
        &self.requirement_targets
    }
}

impl PlannedCall {
    /// Returns the call instruction represented by this edge.
    pub const fn instruction(self) -> GenericLIRValueID {
        self.instruction
    }

    /// Returns the already-resolved callable target.
    pub const fn target(self) -> PlannedCallable {
        self.target
    }
}

/// One reserved and fully traversed node in the reachable function graph.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlannedFunctionInstance {
    id: PlannedFunctionInstanceID,
    key: MonomorphicSpecializationKey,
    origin: PlannedFunctionOrigin,
    evidence: Vec<PlannedConformanceEvidence>,
    calls: Vec<PlannedCall>,
    closure: Option<PlannedFunctionClosure>,
}

impl PlannedFunctionInstance {
    pub const fn id(&self) -> PlannedFunctionInstanceID {
        self.id
    }

    pub const fn key(&self) -> MonomorphicSpecializationKey {
        self.key
    }

    pub const fn origin(&self) -> PlannedFunctionOrigin {
        self.origin
    }

    /// Returns closed witnesses in enclosing-to-inner substitution-frame order.
    pub fn evidence(&self) -> &[PlannedConformanceEvidence] {
        &self.evidence
    }

    pub fn calls(&self) -> &[PlannedCall] {
        &self.calls
    }

    pub(crate) fn closure(&self) -> &PlannedFunctionClosure {
        self.closure
            .as_ref()
            .expect("every published planned instance has closed body facts")
    }
}

/// Planner-closed facts aligned with one source template body.
///
/// Materialization consumes these answers instead of rebuilding a substitution
/// context and risking a second, divergent notion of normalization.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PlannedFunctionClosure {
    pub(crate) parameter_types: Vec<CanonicalSpecializationTermID>,
    pub(crate) return_type: CanonicalSpecializationTermID,
    pub(crate) blocks: Vec<PlannedBlockClosure>,
}

/// Planner-closed facts aligned with one exact source basic block.
///
/// The source ID anchors the facts independently of block presentation. Its
/// parameter and instruction vectors retain the source block's internal order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PlannedBlockClosure {
    pub(crate) source_block: GenericLIRBlockID,
    pub(crate) parameters: Vec<PlannedBlockParameterClosure>,
    pub(crate) instructions: Vec<PlannedInstructionClosure>,
}

/// The closed type of one source block parameter.
///
/// The source value identity makes this fact independent of both block and
/// parameter presentation. Materialization can therefore verify that it is
/// applying the planner's answer to the exact SSA definition that was closed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct PlannedBlockParameterClosure {
    pub(crate) source_value: GenericLIRValueID,
    pub(crate) type_: CanonicalSpecializationTermID,
}

/// The closed result type and optional runtime materialization for one instruction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PlannedInstructionClosure {
    pub(crate) source_result: GenericLIRValueID,
    pub(crate) result_type: CanonicalSpecializationTermID,
    pub(crate) materialization: Option<PlannedRuntimeMaterialization>,
    pub(crate) aggregate: Option<PlannedAggregateOperation>,
}

/// Exact nominal meaning retained for one reachable aggregate instruction.
///
/// The source field identities remain owner-qualified here. Materialization
/// translates them through the planned struct instance rather than treating a
/// field ordinal as a globally meaningful identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum PlannedAggregateOperation {
    Construct {
        structure: PlannedStructInstanceID,
        fields: Vec<GenericLIRFieldID>,
    },
    Project {
        structure: PlannedStructInstanceID,
        field: GenericLIRFieldID,
    },
    Update {
        structure: PlannedStructInstanceID,
        field: GenericLIRFieldID,
    },
}

/// A canonical runtime type paired with the source nominal definition it closes.
///
/// The closed type term, rather than the source definition alone, is the
/// specialization key. The current source subset produces one term per struct.
/// A future generic struct can therefore produce several instances without
/// replacing this plan representation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct PlannedStructSpecializationKey {
    source: GenericLIRStructID,
    type_: CanonicalSpecializationTermID,
}

impl PlannedStructSpecializationKey {
    /// Returns the generic-LIR definition being specialized.
    pub const fn source(self) -> GenericLIRStructID {
        self.source
    }

    /// Returns the canonical closed term denoting this exact nominal instance.
    pub const fn type_(self) -> CanonicalSpecializationTermID {
        self.type_
    }
}

/// The closed type of one exact source stored field.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PlannedStructFieldClosure {
    source: GenericLIRFieldID,
    type_: CanonicalSpecializationTermID,
}

impl PlannedStructFieldClosure {
    /// Returns the owner-qualified source field identity.
    pub const fn source(self) -> GenericLIRFieldID {
        self.source
    }

    /// Returns the field type closed under its owning struct instance.
    pub const fn type_(self) -> CanonicalSpecializationTermID {
        self.type_
    }
}

/// One reachable nominal instance and all of its closed logical fields.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlannedStructInstance {
    id: PlannedStructInstanceID,
    key: PlannedStructSpecializationKey,
    fields: Option<Vec<PlannedStructFieldClosure>>,
}

impl PlannedStructInstance {
    /// Returns this instance's identity in the owning plan.
    pub const fn id(&self) -> PlannedStructInstanceID {
        self.id
    }

    /// Returns the source definition and canonical closed specialization key.
    pub const fn key(&self) -> PlannedStructSpecializationKey {
        self.key
    }

    /// Returns fields in the source definition's logical declaration order.
    pub fn fields(&self) -> &[PlannedStructFieldClosure] {
        self.fields
            .as_deref()
            .expect("every published nominal instance has closed fields")
    }
}

/// A closed compile-time value proven representable by the current runtime IR.
///
/// Readiness performs this classification once, at the symbolic-to-runtime
/// boundary. Later materialization may therefore be mechanical and cannot
/// accidentally preserve an arbitrary compile-time term as executable work.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PlannedRuntimeMaterialization {
    Int32 {
        source_term: CanonicalSpecializationTermID,
        value: i32,
    },
}

/// The type descriptor of a closed compile-time term.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CanonicalSpecializationTermType {
    Known(CanonicalSpecializationTermID),
    UniverseSuccessor(u32),
}

/// A closed value retained by the specialization planner.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum CanonicalSpecializationValue {
    SignedInteger {
        type_: CanonicalSpecializationTermID,
        bit_width: u16,
        value: i128,
    },
    BuiltinType(GenericLIRBuiltinType),
    /// One closed target-carrier type identity with no copied ABI layout.
    TargetCarrierType(crate::GenericLIRTargetCarrier),
    /// A closed nominal type that preserves its source generic-LIR identity.
    ///
    NominalStructType(crate::GenericLIRStructID),
    Universe(u32),
    ProtocolConstructor(GenericLIRProtocolConstructorID),
    ProtocolProposition(CanonicalProtocolProposition),
    ConformanceWitness(CanonicalSpecializationWitnessID),
}

/// A protocol constructor applied to closed compile-time arguments.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct CanonicalProtocolProposition {
    constructor: GenericLIRProtocolConstructorID,
    arguments: Vec<CanonicalSpecializationTermID>,
}

impl CanonicalProtocolProposition {
    pub const fn constructor(&self) -> GenericLIRProtocolConstructorID {
        self.constructor
    }

    pub fn arguments(&self) -> &[CanonicalSpecializationTermID] {
        &self.arguments
    }
}

/// One ordered parameter in a closed, canonical function type.
///
/// The optional external label and closed parameter type both participate in
/// specialization identity. Source-only internal names are absent by the time
/// a function type reaches this plan.
///
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct CanonicalFunctionTypeParameter {
    external_label: Option<String>,
    type_: CanonicalSpecializationTermID,
}

impl CanonicalFunctionTypeParameter {
    /// Returns the exact external label, or `None` for an unlabeled slot.
    ///
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the closed term denoting this parameter's type.
    ///
    pub const fn type_(&self) -> CanonicalSpecializationTermID {
        self.type_
    }
}

/// The structural form of a closed compile-time term.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum CanonicalSpecializationTermKind {
    Concrete(CanonicalSpecializationValue),
    /// A closed recursive target-pointer type retaining authenticated source identity.
    TargetPointerType {
        constructor: crate::GenericLIRTargetPointerConstructorDeclarationID,
        pointee: CanonicalSpecializationTermID,
    },
    IntrinsicApplication {
        intrinsic: GenericLIRCompileTimeIntrinsic,
        arguments: Vec<CanonicalSpecializationTermID>,
    },
    /// A closed function type retained for specialization identity without a
    /// corresponding first-class runtime representation.
    ///
    FunctionType {
        /// Ordered parameter types with their exact optional external labels.
        ///
        parameters: Vec<CanonicalFunctionTypeParameter>,
        /// Closed callable effects participating in specialization identity.
        effects: LIRCallableEffects,
        /// The closed term denoting the function result type.
        ///
        result_type: CanonicalSpecializationTermID,
    },
    Specialization {
        declaration: GenericLIRDeclarationID,
        environment: CanonicalSpecializationEnvironmentID,
        arguments: Vec<CanonicalSpecializationTermID>,
    },
}

/// One closed, structurally interned compile-time term.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalSpecializationTerm {
    id: CanonicalSpecializationTermID,
    type_descriptor: CanonicalSpecializationTermType,
    kind: CanonicalSpecializationTermKind,
}

impl CanonicalSpecializationTerm {
    pub const fn id(&self) -> CanonicalSpecializationTermID {
        self.id
    }

    pub const fn type_descriptor(&self) -> CanonicalSpecializationTermType {
        self.type_descriptor
    }

    pub const fn kind(&self) -> &CanonicalSpecializationTermKind {
        &self.kind
    }
}

/// One closed application frame in a persistent substitution chain.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum CanonicalSpecializationEnvironmentKind {
    Empty,
    Frame {
        parent: CanonicalSpecializationEnvironmentID,
        generic: GenericLIRGenericID,
        arguments: Vec<CanonicalSpecializationTermID>,
        evidence: Vec<CanonicalSpecializationWitnessID>,
    },
}

/// One interned environment used by specialization keys and closed references.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalSpecializationEnvironment {
    id: CanonicalSpecializationEnvironmentID,
    kind: CanonicalSpecializationEnvironmentKind,
}

impl CanonicalSpecializationEnvironment {
    pub const fn id(&self) -> CanonicalSpecializationEnvironmentID {
        self.id
    }

    pub const fn kind(&self) -> &CanonicalSpecializationEnvironmentKind {
        &self.kind
    }
}

/// A declaration occurrence after all enclosing substitutions are concrete.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct CanonicalDeclarationReference {
    declaration: GenericLIRDeclarationID,
    environment: CanonicalSpecializationEnvironmentID,
}

impl CanonicalDeclarationReference {
    pub const fn declaration(self) -> GenericLIRDeclarationID {
        self.declaration
    }

    pub const fn environment(self) -> CanonicalSpecializationEnvironmentID {
        self.environment
    }
}

/// A selected witness implementation after substitution closure.
///
/// Function and generic references carry the canonical environments that close
/// their enclosing binders. Foreign declarations and target operations have
/// closed logical signatures already, so their program-owned identities cross
/// this boundary without an invented substitution frame. They remain distinct
/// here even though the current planner rejects them before constructing a
/// [`PlannedCallable`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CanonicalRequirementImplementationReference {
    Function {
        template: GenericLIRFunctionID,
        environment: CanonicalSpecializationEnvironmentID,
    },
    Generic {
        generic: GenericLIRGenericID,
        environment: CanonicalSpecializationEnvironmentID,
    },
    ForeignFunction(GenericLIRForeignFunctionDeclarationID),
    TargetOperation(GenericLIRTargetOperationDeclarationID),
    KernelIntrinsic(GenericLIRKernelIntrinsic),
}

/// One positionally matched entry in a closed protocol witness table.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct CanonicalRequirementWitness {
    requirement: CanonicalDeclarationReference,
    implementation: CanonicalRequirementImplementationReference,
}

impl CanonicalRequirementWitness {
    pub const fn requirement(self) -> CanonicalDeclarationReference {
        self.requirement
    }

    pub const fn implementation(self) -> CanonicalRequirementImplementationReference {
        self.implementation
    }
}

/// Complete closed evidence for one protocol proposition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalSpecializationWitness {
    id: CanonicalSpecializationWitnessID,
    source: GenericLIRConformanceWitnessID,
    proposition: CanonicalProtocolProposition,
    implementation: GenericLIRImplementationID,
    implementation_environment: CanonicalSpecializationEnvironmentID,
    requirements: Vec<CanonicalRequirementWitness>,
}

impl CanonicalSpecializationWitness {
    pub const fn id(&self) -> CanonicalSpecializationWitnessID {
        self.id
    }

    pub const fn source(&self) -> GenericLIRConformanceWitnessID {
        self.source
    }

    pub const fn proposition(&self) -> &CanonicalProtocolProposition {
        &self.proposition
    }

    pub const fn implementation(&self) -> GenericLIRImplementationID {
        self.implementation
    }

    pub const fn implementation_environment(&self) -> CanonicalSpecializationEnvironmentID {
        self.implementation_environment
    }

    pub fn requirements(&self) -> &[CanonicalRequirementWitness] {
        &self.requirements
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct CanonicalWitnessKey {
    source: GenericLIRConformanceWitnessID,
    proposition: CanonicalProtocolProposition,
    implementation: GenericLIRImplementationID,
    implementation_environment: CanonicalSpecializationEnvironmentID,
    requirements: Vec<CanonicalRequirementWitness>,
}

/// The complete finite graph requested by the native specialization policy.
#[derive(Debug)]
pub struct MonomorphizationPlan {
    id: MonomorphizationPlanID,
    target_description: TargetDescription,
    empty_environment: CanonicalSpecializationEnvironmentID,
    roots: Vec<PlannedFunctionInstanceID>,
    instances: Vec<PlannedFunctionInstance>,
    structs: Vec<PlannedStructInstance>,
    terms: Vec<CanonicalSpecializationTerm>,
    environments: Vec<CanonicalSpecializationEnvironment>,
    witnesses: Vec<CanonicalSpecializationWitness>,
}

impl MonomorphizationPlan {
    /// Returns the exact target evidence selected before semantic checking.
    pub const fn target_description(&self) -> TargetDescription {
        self.target_description
    }

    /// Returns roots in stable module and binding presentation order.
    pub fn roots(&self) -> &[PlannedFunctionInstanceID] {
        &self.roots
    }

    /// Returns instances in stable reservation order.
    pub fn instances(&self) -> &[PlannedFunctionInstance] {
        &self.instances
    }

    pub fn instance(&self, id: PlannedFunctionInstanceID) -> Option<&PlannedFunctionInstance> {
        (id.owner == self.id)
            .then(|| self.instances.get(id.index))
            .flatten()
    }

    /// Returns reachable nominal instances in stable reservation order.
    ///
    /// This is the transitive closure of types used by reachable functions and
    /// their stored fields, not an inventory of every unused generic-LIR struct.
    pub fn struct_instances(&self) -> &[PlannedStructInstance] {
        &self.structs
    }

    /// Resolves an instance only when its identity belongs to this exact plan.
    pub fn struct_instance(&self, id: PlannedStructInstanceID) -> Option<&PlannedStructInstance> {
        (id.owner == self.id)
            .then(|| self.structs.get(id.index))
            .flatten()
    }

    /// Resolves the nominal instance denoted by one plan-owned closed type.
    pub fn struct_instance_for_type(
        &self,
        type_: CanonicalSpecializationTermID,
    ) -> Option<&PlannedStructInstance> {
        self.term(type_)?;
        self.structs
            .iter()
            .find(|instance| instance.key.type_ == type_)
    }

    pub fn term(&self, id: CanonicalSpecializationTermID) -> Option<&CanonicalSpecializationTerm> {
        (id.owner == self.id)
            .then(|| self.terms.get(id.index))
            .flatten()
    }

    pub fn environment(
        &self,
        id: CanonicalSpecializationEnvironmentID,
    ) -> Option<&CanonicalSpecializationEnvironment> {
        (id.owner == self.id)
            .then(|| self.environments.get(id.index))
            .flatten()
    }

    pub const fn empty_environment(&self) -> CanonicalSpecializationEnvironmentID {
        self.empty_environment
    }

    pub fn witness(
        &self,
        id: CanonicalSpecializationWitnessID,
    ) -> Option<&CanonicalSpecializationWitness> {
        (id.owner == self.id)
            .then(|| self.witnesses.get(id.index))
            .flatten()
    }
}

/// Discovers the finite, closed graph of native function and nominal instances.
///
/// The request is atomic: a residual binder, abstract witness, recursively
/// expanding key, or unsupported reachable runtime operation returns
/// diagnostics and no partially usable plan.
pub fn plan_monomorphic_specializations(
    program: &GenericLIRProgram,
) -> Result<MonomorphizationPlan, MonomorphizationPlanningError> {
    Planner::new(program).run()
}

#[derive(Clone, Debug, Default)]
struct ClosingContext {
    binders: HashMap<GenericLIRBinderID, CanonicalSpecializationTermID>,
    evidence: HashMap<GenericLIRConformanceRequirementID, CanonicalSpecializationWitnessID>,
}

struct Planner<'program> {
    program: &'program GenericLIRProgram,
    id: MonomorphizationPlanID,
    empty_environment: CanonicalSpecializationEnvironmentID,
    roots: Vec<PlannedFunctionInstanceID>,
    instances: Vec<PlannedFunctionInstance>,
    edges: Vec<Vec<PlanningEdge>>,
    keys: HashMap<MonomorphicSpecializationKey, PlannedFunctionInstanceID>,
    structs: Vec<PlannedStructInstance>,
    struct_keys: HashMap<PlannedStructSpecializationKey, PlannedStructInstanceID>,
    terms: Vec<CanonicalSpecializationTerm>,
    term_interning: HashMap<
        (
            CanonicalSpecializationTermType,
            CanonicalSpecializationTermKind,
        ),
        CanonicalSpecializationTermID,
    >,
    environments: Vec<CanonicalSpecializationEnvironment>,
    environment_interning:
        HashMap<CanonicalSpecializationEnvironmentKind, CanonicalSpecializationEnvironmentID>,
    witnesses: Vec<CanonicalSpecializationWitness>,
    witness_interning: HashMap<CanonicalWitnessKey, CanonicalSpecializationWitnessID>,
}

#[derive(Clone, Copy)]
struct PlanningEdge {
    target: PlannedFunctionInstanceID,
    source_span: Option<Span>,
}

impl<'program> Planner<'program> {
    fn new(program: &'program GenericLIRProgram) -> Self {
        let raw = NEXT_MONOMORPHIZATION_PLAN_ID
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
                next.checked_add(1)
            })
            .expect("monomorphization plan identity space exhausted");
        let id = MonomorphizationPlanID(raw);
        let empty_environment = CanonicalSpecializationEnvironmentID::new(id, 0);
        let empty_kind = CanonicalSpecializationEnvironmentKind::Empty;
        Self {
            program,
            id,
            empty_environment,
            roots: Vec::new(),
            instances: Vec::new(),
            edges: Vec::new(),
            keys: HashMap::new(),
            structs: Vec::new(),
            struct_keys: HashMap::new(),
            terms: Vec::new(),
            term_interning: HashMap::new(),
            environments: vec![CanonicalSpecializationEnvironment {
                id: empty_environment,
                kind: empty_kind.clone(),
            }],
            environment_interning: HashMap::from([(empty_kind, empty_environment)]),
            witnesses: Vec::new(),
            witness_interning: HashMap::new(),
        }
    }

    fn run(mut self) -> Result<MonomorphizationPlan, MonomorphizationPlanningError> {
        self.reserve_roots();

        // Discover the complete callable graph before asking whether its
        // runtime types are representable. Bodyless call kinds are a missing
        // specialization capability, not a runtime-type capability failure,
        // so their complete source-ordered diagnostic batch takes precedence.
        let mut external_call_diagnostics = Vec::new();
        let mut diagnosed_source_calls = HashSet::new();
        let mut next = 0;
        while next < self.instances.len() {
            self.discover_instance_reachability(
                PlannedFunctionInstanceID::new(self.id, next),
                &mut external_call_diagnostics,
                &mut diagnosed_source_calls,
            )?;
            next += 1;
        }
        if !external_call_diagnostics.is_empty() {
            return Err(MonomorphizationPlanningError {
                diagnostics: external_call_diagnostics,
            });
        }

        for index in 0..self.instances.len() {
            self.close_instance_runtime(PlannedFunctionInstanceID::new(self.id, index))?;
        }

        // Nominal closure is a second worklist because closing one field type
        // can discover another struct. Function traversal reserves the roots;
        // this loop computes their complete transitive field-type closure.
        let mut next_struct = 0;
        while next_struct < self.structs.len() {
            self.close_struct_instance(PlannedStructInstanceID::new(self.id, next_struct))?;
            next_struct += 1;
        }

        let plan = MonomorphizationPlan {
            id: self.id,
            target_description: self.program.target_description(),
            empty_environment: self.empty_environment,
            roots: self.roots,
            instances: self.instances,
            structs: self.structs,
            terms: self.terms,
            environments: self.environments,
            witnesses: self.witnesses,
        };
        plan.assert_structural_invariants(self.program);
        Ok(plan)
    }

    /// Root collection follows primary presentation and excludes generic
    /// wrappers plus every dependency declaration. Prelude and environment
    /// helpers become reachable only through calls already selected in HIR.
    fn reserve_roots(&mut self) {
        for module in self.program.modules() {
            for binding_id in module.bindings() {
                let binding = self
                    .program
                    .binding(*binding_id)
                    .expect("module binding belongs to its generic LIR program");
                if !matches!(
                    binding.origin(),
                    crate::GenericLIRBindingOrigin::PrimarySource { .. }
                ) {
                    continue;
                }
                let declaration = self
                    .program
                    .declaration(binding.outermost_content())
                    .expect("binding content belongs to its generic LIR program");
                let GenericLIRDeclarationKind::Function(template) = declaration.kind() else {
                    continue;
                };
                let key = MonomorphicSpecializationKey {
                    template,
                    environment: self.empty_environment,
                };
                let origin = PlannedFunctionOrigin::Root {
                    module: module.id(),
                    binding: binding.id(),
                    source_span: self
                        .program
                        .function(template)
                        .expect("function content resolves its template")
                        .source_span(),
                };
                let id = self.reserve(key, origin);
                self.roots.push(id);
            }
        }
    }

    fn reserve(
        &mut self,
        key: MonomorphicSpecializationKey,
        origin: PlannedFunctionOrigin,
    ) -> PlannedFunctionInstanceID {
        if let Some(existing) = self.keys.get(&key) {
            return *existing;
        }
        let id = PlannedFunctionInstanceID::new(self.id, self.instances.len());
        self.instances.push(PlannedFunctionInstance {
            id,
            key,
            origin,
            evidence: Vec::new(),
            calls: Vec::new(),
            closure: None,
        });
        self.edges.push(Vec::new());
        self.keys.insert(key, id);
        id
    }

    /// Closes a term used as a runtime type and records any nominal instance.
    ///
    /// `close_term` also serves purely compile-time facts. Reserving nominal
    /// definitions only here keeps the native set equal to reachable runtime
    /// types plus the transitive stored-field types closed below.
    fn close_runtime_type(
        &mut self,
        source: GenericLIRCompileTimeTermID,
        context: &ClosingContext,
        span: Option<Span>,
    ) -> Result<CanonicalSpecializationTermID, MonomorphizationPlanningError> {
        let closed = self.close_term(source, context, span)?;
        let structure = match &self.terms[closed.index].kind {
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::NominalStructType(structure),
            ) => Some(*structure),
            _ => None,
        };
        if let Some(structure) = structure {
            self.reserve_struct_instance(structure, closed);
        }
        Ok(closed)
    }

    fn reserve_struct_instance(
        &mut self,
        source: GenericLIRStructID,
        type_: CanonicalSpecializationTermID,
    ) -> PlannedStructInstanceID {
        let key = PlannedStructSpecializationKey { source, type_ };
        if let Some(existing) = self.struct_keys.get(&key) {
            return *existing;
        }

        let id = PlannedStructInstanceID::new(self.id, self.structs.len());
        self.structs.push(PlannedStructInstance {
            id,
            key,
            fields: None,
        });
        self.struct_keys.insert(key, id);
        id
    }

    /// Closes a reserved definition under its nominal instance's context.
    ///
    /// Non-generic source structs currently have an empty context. The key is
    /// nevertheless the complete canonical type term, and this method is the
    /// single seam where a future specialized nominal term can reconstruct its
    /// binder and evidence context before field types are closed.
    fn close_struct_instance(
        &mut self,
        id: PlannedStructInstanceID,
    ) -> Result<(), MonomorphizationPlanningError> {
        let key = self.structs[id.index].key;
        let definition = self
            .program
            .struct_definition(key.source)
            .expect("a planned nominal instance retains its source definition");
        assert!(matches!(
            &self.terms[key.type_.index].kind,
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::NominalStructType(source)
            ) if *source == key.source
        ));
        let fields = definition
            .fields()
            .iter()
            .map(|field| {
                (
                    field.id(),
                    field.declared_type().term(),
                    Some(field.annotation_span()),
                )
            })
            .collect::<Vec<_>>();
        let context = ClosingContext::default();
        let fields = fields
            .into_iter()
            .map(|(source, type_, span)| {
                Ok(PlannedStructFieldClosure {
                    source,
                    type_: self.close_runtime_type(type_, &context, span)?,
                })
            })
            .collect::<Result<Vec<_>, MonomorphizationPlanningError>>()?;
        assert!(self.structs[id.index].fields.replace(fields).is_none());
        Ok(())
    }

    /// Resolves the planned closed instance named by an aggregate operation.
    fn close_aggregate_structure(
        &mut self,
        source: GenericLIRStructID,
        context: &ClosingContext,
        span: Option<Span>,
    ) -> Result<PlannedStructInstanceID, MonomorphizationPlanningError> {
        let definition = self
            .program
            .struct_definition(source)
            .expect("an aggregate operation names a published generic-LIR struct");
        let type_ = self.close_runtime_type(definition.type_().term(), context, span)?;
        Ok(self.reserve_struct_instance(source, type_))
    }

    /// Follows callable and evidence edges without closing runtime carriers.
    ///
    /// This first planning phase is deliberately narrower than native
    /// representation closure. It can therefore report every reachable
    /// foreign or target-operation call even when an operand's pointer-shaped
    /// target type is itself not yet representable. A source instruction is
    /// diagnosed only at its first reachable specialization; subsequent
    /// instances still have their ordinary call edges followed so downstream
    /// reachability is exact.
    fn discover_instance_reachability(
        &mut self,
        instance_id: PlannedFunctionInstanceID,
        external_call_diagnostics: &mut Vec<Diagnostic>,
        diagnosed_source_calls: &mut HashSet<GenericLIRValueID>,
    ) -> Result<(), MonomorphizationPlanningError> {
        let key = self.instances[instance_id.index].key;
        let function = self
            .program
            .function(key.template)
            .expect("planned template belongs to its generic LIR program");
        let context = self.context_for_environment(key.environment);
        let declaration_span = function.source_span();

        let evidence_source_span = self.evidence_reachability_span(instance_id, declaration_span);
        let evidence =
            self.plan_conformance_evidence(instance_id, key.environment, evidence_source_span)?;
        self.instances[instance_id.index].evidence = evidence;
        if let Some(recursive_span) = self.changing_key_path_span() {
            return Err(self.diagnostic(
                "recursive conformance evidence expands to a different specialization",
                Some(recursive_span),
                "this selected requirement changes the active specialization key",
            ));
        }

        let mut calls = Vec::new();
        for block in function.blocks() {
            for instruction in block.instructions() {
                let GenericLIRInstructionKind::Call { callable, .. } = instruction.kind() else {
                    continue;
                };
                let target = match callable {
                    GenericLIRCallableReference::KernelIntrinsic(intrinsic) => {
                        Some(PlannedCallable::KernelIntrinsic(*intrinsic))
                    }
                    GenericLIRCallableReference::Function(reference) => {
                        let (environment, _) = self.close_environment(
                            reference.environment(),
                            &context,
                            instruction.source_span().or(declaration_span),
                        )?;
                        let requested_key = MonomorphicSpecializationKey {
                            template: reference.template(),
                            environment,
                        };
                        let target = self.request_call_target(
                            instance_id,
                            requested_key,
                            instruction.result(),
                            instruction.source_span(),
                        );
                        self.edges[instance_id.index].push(PlanningEdge {
                            target,
                            source_span: instruction.source_span(),
                        });
                        if let Some(recursive_span) = self.changing_key_path_span() {
                            return Err(self.diagnostic(
                                "recursive generic call expands to a different specialization",
                                Some(recursive_span),
                                "this recursive call changes the active specialization key",
                            ));
                        }
                        Some(PlannedCallable::Function(target))
                    }
                    GenericLIRCallableReference::ForeignFunction(foreign) => {
                        if diagnosed_source_calls.insert(instruction.result()) {
                            external_call_diagnostics.push(self.foreign_function_call_diagnostic(
                                *foreign,
                                instruction.source_span(),
                            ));
                        }
                        None
                    }
                    GenericLIRCallableReference::TargetOperation(operation) => {
                        if diagnosed_source_calls.insert(instruction.result()) {
                            external_call_diagnostics.push(self.target_operation_call_diagnostic(
                                *operation,
                                instruction.source_span(),
                            ));
                        }
                        None
                    }
                };
                if let Some(target) = target {
                    calls.push(PlannedCall {
                        instruction: instruction.result(),
                        target,
                    });
                }
            }
        }
        self.instances[instance_id.index].calls = calls;
        Ok(())
    }

    /// Returns the source edge that made an instance's conformance evidence reachable.
    ///
    /// A call-origin instance uses that call, and a requirement implementation
    /// inherits the source edge already carried by its evidence origin. Thus a
    /// nested witness is blamed on the nearest source edge that introduced its
    /// concrete evidence, rather than on the reached template declaration.
    /// Roots have no incoming edge, so their declaration is the only anchor.
    fn evidence_reachability_span(
        &self,
        instance: PlannedFunctionInstanceID,
        declaration_span: Option<Span>,
    ) -> Option<Span> {
        let origin = self.instances[instance.index].origin;
        match origin {
            PlannedFunctionOrigin::Root { source_span, .. }
            | PlannedFunctionOrigin::Call { source_span, .. }
            | PlannedFunctionOrigin::Evidence { source_span, .. } => {
                source_span.or(declaration_span)
            }
        }
    }

    /// Closes runtime definition types after call-kind capability validation.
    ///
    /// Reachability discovery has already recorded all supported call targets,
    /// so this phase is a mechanical closure of body representation. Keeping it
    /// separate is what prevents an unsupported pointer-shaped target type from
    /// obscuring the more useful unsupported-call diagnostic.
    fn close_instance_runtime(
        &mut self,
        instance_id: PlannedFunctionInstanceID,
    ) -> Result<(), MonomorphizationPlanningError> {
        let key = self.instances[instance_id.index].key;
        let function = self
            .program
            .function(key.template)
            .expect("planned template belongs to its generic LIR program");
        let context = self.context_for_environment(key.environment);
        let declaration_span = function.source_span();
        let parameter_types = function
            .parameters()
            .iter()
            .map(|parameter| {
                self.close_runtime_type(parameter.type_().term(), &context, declaration_span)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let return_type =
            self.close_runtime_type(function.return_type().term(), &context, declaration_span)?;

        // Body closure records every runtime definition's type alongside its
        // exact source identity. Blocks retain presentation for deterministic
        // materialization, while the IDs make that alignment explicit rather
        // than positional by convention.
        let mut closed_blocks = Vec::with_capacity(function.blocks().len());
        for block in function.blocks() {
            let closed_parameters = block
                .parameters()
                .iter()
                .map(|parameter| {
                    let type_ = self.close_runtime_type(
                        parameter.type_().term(),
                        &context,
                        parameter.source_span().or(declaration_span),
                    )?;
                    Ok(PlannedBlockParameterClosure {
                        source_value: parameter.value(),
                        type_,
                    })
                })
                .collect::<Result<Vec<_>, MonomorphizationPlanningError>>()?;
            let mut closed_instructions = Vec::with_capacity(block.instructions().len());
            for instruction in block.instructions() {
                let result_type = self.close_runtime_type(
                    instruction.result_type().term(),
                    &context,
                    instruction.source_span().or(declaration_span),
                )?;
                let mut materialization = None;
                let mut aggregate = None;
                match instruction.kind() {
                    GenericLIRInstructionKind::UnitConstant
                    | GenericLIRInstructionKind::BooleanConstant(_)
                    | GenericLIRInstructionKind::IntegerConstant(_)
                    | GenericLIRInstructionKind::Call { .. } => {}
                    GenericLIRInstructionKind::ConstructStruct {
                        structure,
                        initializers,
                    } => {
                        aggregate = Some(PlannedAggregateOperation::Construct {
                            structure: self.close_aggregate_structure(
                                *structure,
                                &context,
                                instruction.source_span().or(declaration_span),
                            )?,
                            fields: initializers
                                .iter()
                                .map(|initializer| initializer.field())
                                .collect(),
                        });
                    }
                    GenericLIRInstructionKind::ProjectField { field, .. } => {
                        aggregate = Some(PlannedAggregateOperation::Project {
                            structure: self.close_aggregate_structure(
                                field.structure(),
                                &context,
                                instruction.source_span().or(declaration_span),
                            )?,
                            field: *field,
                        });
                    }
                    GenericLIRInstructionKind::UpdateField { field, .. } => {
                        aggregate = Some(PlannedAggregateOperation::Update {
                            structure: self.close_aggregate_structure(
                                field.structure(),
                                &context,
                                instruction.source_span().or(declaration_span),
                            )?,
                            field: *field,
                        });
                    }
                    GenericLIRInstructionKind::MaterializeCompileTimeTerm { term } => {
                        let term = self.close_term(
                            *term,
                            &context,
                            instruction.source_span().or(declaration_span),
                        )?;
                        materialization = Some(self.plan_runtime_materialization(
                            term,
                            result_type,
                            instruction.source_span().or(declaration_span),
                        )?);
                    }
                }
                closed_instructions.push(PlannedInstructionClosure {
                    source_result: instruction.result(),
                    result_type,
                    materialization,
                    aggregate,
                });
            }
            closed_blocks.push(PlannedBlockClosure {
                source_block: block.id(),
                parameters: closed_parameters,
                instructions: closed_instructions,
            });
        }
        self.instances[instance_id.index].closure = Some(PlannedFunctionClosure {
            parameter_types,
            return_type,
            blocks: closed_blocks,
        });
        Ok(())
    }

    /// Makes every selected requirement implementation addressable in the
    /// eventual monomorphic graph. Selection has already happened in semantic
    /// analysis; this operation only follows the closed positional map.
    fn plan_conformance_evidence(
        &mut self,
        consumer: PlannedFunctionInstanceID,
        environment: CanonicalSpecializationEnvironmentID,
        source_span: Option<Span>,
    ) -> Result<Vec<PlannedConformanceEvidence>, MonomorphizationPlanningError> {
        self.environment_witnesses(environment)
            .into_iter()
            .map(|witness_id| {
                let requirements = self
                    .witnesses
                    .get(witness_id.index)
                    .filter(|_| witness_id.owner == self.id)
                    .expect("closed environment evidence belongs to its plan")
                    .requirements
                    .clone();
                let requirement_targets = requirements
                    .into_iter()
                    .map(|mapping| {
                        self.plan_requirement_target(
                            consumer,
                            witness_id,
                            mapping.implementation(),
                            source_span,
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(PlannedConformanceEvidence {
                    witness: witness_id,
                    requirement_targets,
                })
            })
            .collect()
    }

    fn environment_witnesses(
        &self,
        environment: CanonicalSpecializationEnvironmentID,
    ) -> Vec<CanonicalSpecializationWitnessID> {
        let mut frames = Vec::new();
        let mut cursor = environment;
        loop {
            match self
                .environments
                .get(cursor.index)
                .filter(|_| cursor.owner == self.id)
                .expect("planned evidence uses a canonical environment")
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

    fn plan_requirement_target(
        &mut self,
        consumer: PlannedFunctionInstanceID,
        witness: CanonicalSpecializationWitnessID,
        implementation: CanonicalRequirementImplementationReference,
        source_span: Option<Span>,
    ) -> Result<PlannedCallable, MonomorphizationPlanningError> {
        let (template, environment) = match implementation {
            CanonicalRequirementImplementationReference::Function {
                template,
                environment,
            } => (template, environment),
            CanonicalRequirementImplementationReference::Generic {
                generic,
                environment: _,
            } => {
                let generic_span = self
                    .program
                    .generic(generic)
                    .expect("a generic requirement target belongs to its generic LIR program")
                    .source_span()
                    .or(source_span);
                return Err(self.diagnostic(
                    "native specialization cannot seal a generic protocol requirement implementation",
                    generic_span,
                    "this selected implementation still requires call-site generic arguments",
                ));
            }
            CanonicalRequirementImplementationReference::ForeignFunction(foreign) => {
                return Err(
                    self.foreign_requirement_implementation_diagnostic(foreign, source_span)
                );
            }
            CanonicalRequirementImplementationReference::TargetOperation(operation) => {
                return Err(self.target_operation_requirement_implementation_diagnostic(
                    operation,
                    source_span,
                ));
            }
            CanonicalRequirementImplementationReference::KernelIntrinsic(intrinsic) => {
                return Ok(PlannedCallable::KernelIntrinsic(intrinsic));
            }
        };
        let target = self.reserve(
            MonomorphicSpecializationKey {
                template,
                environment,
            },
            PlannedFunctionOrigin::Evidence {
                consumer,
                witness,
                source_span,
            },
        );
        self.edges[consumer.index].push(PlanningEdge {
            target,
            source_span,
        });
        Ok(PlannedCallable::Function(target))
    }

    fn request_call_target(
        &mut self,
        caller: PlannedFunctionInstanceID,
        key: MonomorphicSpecializationKey,
        instruction: GenericLIRValueID,
        source_span: Option<Span>,
    ) -> PlannedFunctionInstanceID {
        if let Some(existing) = self.keys.get(&key) {
            return *existing;
        }
        self.reserve(
            key,
            PlannedFunctionOrigin::Call {
                caller,
                instruction,
                source_span,
            },
        )
    }

    /// Reports whether any root-to-call path re-enters one template under a
    /// different key.  The check uses the complete graph accumulated so far,
    /// rather than an instance's first-discovery origin: a shared instance can
    /// acquire additional callers after it has already been traversed.
    fn changing_key_path_span(&self) -> Option<Span> {
        self.roots.iter().find_map(|root| {
            self.path_changes_key(
                *root,
                None,
                &mut HashMap::new(),
                &mut vec![false; self.instances.len()],
            )
        })
    }

    fn path_changes_key(
        &self,
        instance_id: PlannedFunctionInstanceID,
        incoming_span: Option<Span>,
        active_templates: &mut HashMap<GenericLIRFunctionID, MonomorphicSpecializationKey>,
        active_instances: &mut [bool],
    ) -> Option<Span> {
        if active_instances[instance_id.index] {
            // Interning means revisiting one instance also revisits precisely
            // the same key; this is ordinary direct or mutual recursion.
            return None;
        }
        let key = self.instances[instance_id.index].key;
        if active_templates
            .get(&key.template)
            .is_some_and(|active| *active != key)
        {
            return Some(incoming_span.expect("every non-root planned call has a source span"));
        }

        let previous = active_templates.insert(key.template, key);
        active_instances[instance_id.index] = true;
        let changes = self.edges[instance_id.index].iter().find_map(|edge| {
            self.path_changes_key(
                edge.target,
                edge.source_span,
                active_templates,
                active_instances,
            )
        });
        active_instances[instance_id.index] = false;
        if let Some(previous) = previous {
            active_templates.insert(key.template, previous);
        } else {
            active_templates.remove(&key.template);
        }
        changes
    }

    fn close_environment(
        &mut self,
        source_id: GenericLIRSubstitutionEnvironmentID,
        outer: &ClosingContext,
        span: Option<Span>,
    ) -> Result<(CanonicalSpecializationEnvironmentID, ClosingContext), MonomorphizationPlanningError>
    {
        let source = self
            .program
            .environment(source_id)
            .expect("substitution environment belongs to its generic LIR program");
        let GenericLIRSubstitutionEnvironmentKind::Frame {
            parent,
            generic,
            arguments,
            evidence,
        } = source.kind()
        else {
            return Ok((self.empty_environment, outer.clone()));
        };

        let (closed_parent, mut context) = self.close_environment(*parent, outer, span)?;
        let closed_arguments = arguments
            .iter()
            .map(|argument| self.close_term(*argument, &context, span))
            .collect::<Result<Vec<_>, _>>()?;
        let closed_evidence = evidence
            .iter()
            .map(|evidence| self.close_evidence(*evidence, &context, span))
            .collect::<Result<Vec<_>, _>>()?;
        let generic_id = generic.generic();
        let kind = CanonicalSpecializationEnvironmentKind::Frame {
            parent: closed_parent,
            generic: generic_id,
            arguments: closed_arguments.clone(),
            evidence: closed_evidence.clone(),
        };
        let environment = self.intern_environment(kind);
        let generic = self
            .program
            .generic(generic_id)
            .expect("substitution generic belongs to its generic LIR program");
        context
            .binders
            .extend(generic.binders().iter().copied().zip(closed_arguments));
        context
            .evidence
            .extend(generic.requirements().iter().copied().zip(closed_evidence));
        Ok((environment, context))
    }

    fn context_for_environment(
        &self,
        environment: CanonicalSpecializationEnvironmentID,
    ) -> ClosingContext {
        let mut frames = Vec::new();
        let mut cursor = environment;
        loop {
            let current = self
                .environments
                .get(cursor.index)
                .filter(|_| cursor.owner == self.id)
                .expect("specialization environment belongs to its plan");
            match &current.kind {
                CanonicalSpecializationEnvironmentKind::Empty => break,
                CanonicalSpecializationEnvironmentKind::Frame { parent, .. } => {
                    frames.push(cursor);
                    cursor = *parent;
                }
            }
        }

        let mut context = ClosingContext::default();
        for frame_id in frames.into_iter().rev() {
            let CanonicalSpecializationEnvironmentKind::Frame {
                generic,
                arguments,
                evidence,
                ..
            } = &self.environments[frame_id.index].kind
            else {
                unreachable!("collected canonical environment frames are nonempty")
            };
            let source_generic = self
                .program
                .generic(*generic)
                .expect("canonical frame generic belongs to its generic LIR program");
            context.binders.extend(
                source_generic
                    .binders()
                    .iter()
                    .copied()
                    .zip(arguments.iter().copied()),
            );
            context.evidence.extend(
                source_generic
                    .requirements()
                    .iter()
                    .copied()
                    .zip(evidence.iter().copied()),
            );
        }
        context
    }

    fn close_term(
        &mut self,
        source_id: GenericLIRCompileTimeTermID,
        context: &ClosingContext,
        span: Option<Span>,
    ) -> Result<CanonicalSpecializationTermID, MonomorphizationPlanningError> {
        let source = self
            .program
            .term(source_id)
            .expect("compile-time term belongs to its generic LIR program");
        if let GenericLIRCompileTimeTermKind::Binder(reference) = source.kind() {
            return context
                .binders
                .get(&reference.binder())
                .copied()
                .ok_or_else(|| {
                    self.diagnostic(
                        "native specialization requires a concrete compile-time argument",
                        span,
                        "this reachable specialization retains a symbolic binder",
                    )
                });
        }

        let type_descriptor = match source.type_descriptor() {
            GenericLIRCompileTimeTermType::Known(type_) => CanonicalSpecializationTermType::Known(
                self.close_term(type_.term(), context, span)?,
            ),
            GenericLIRCompileTimeTermType::UniverseSuccessor(level) => {
                CanonicalSpecializationTermType::UniverseSuccessor(level)
            }
        };
        let kind =
            match source.kind() {
                GenericLIRCompileTimeTermKind::Concrete(value) => {
                    CanonicalSpecializationTermKind::Concrete(match value {
                        GenericLIRConcreteValue::SignedInteger {
                            type_,
                            bit_width,
                            value,
                        } => CanonicalSpecializationValue::SignedInteger {
                            type_: self.close_term(type_.term(), context, span)?,
                            bit_width: *bit_width,
                            value: *value,
                        },
                        GenericLIRConcreteValue::BuiltinType(type_) => {
                            CanonicalSpecializationValue::BuiltinType(*type_)
                        }
                        GenericLIRConcreteValue::TargetCarrierType(carrier) => {
                            CanonicalSpecializationValue::TargetCarrierType(*carrier)
                        }
                        GenericLIRConcreteValue::NominalStructType(structure) => {
                            CanonicalSpecializationValue::NominalStructType(*structure)
                        }
                        GenericLIRConcreteValue::Universe(level) => {
                            CanonicalSpecializationValue::Universe(*level)
                        }
                        GenericLIRConcreteValue::ProtocolConstructor(constructor) => {
                            CanonicalSpecializationValue::ProtocolConstructor(*constructor)
                        }
                        GenericLIRConcreteValue::ProtocolProposition(proposition) => {
                            CanonicalSpecializationValue::ProtocolProposition(
                                self.close_proposition(*proposition, context, span)?,
                            )
                        }
                        GenericLIRConcreteValue::ConformanceWitness(witness) => {
                            CanonicalSpecializationValue::ConformanceWitness(
                                self.close_witness(*witness, context, span)?,
                            )
                        }
                    })
                }
                GenericLIRCompileTimeTermKind::IntrinsicApplication {
                    intrinsic,
                    arguments,
                } => {
                    let arguments = arguments
                        .iter()
                        .map(|argument| self.close_term(*argument, context, span))
                        .collect::<Result<Vec<_>, _>>()?;
                    if let Some(value) = self.fold_intrinsic(*intrinsic, &arguments) {
                        value
                    } else {
                        CanonicalSpecializationTermKind::IntrinsicApplication {
                            intrinsic: *intrinsic,
                            arguments,
                        }
                    }
                }
                GenericLIRCompileTimeTermKind::TargetPointerType {
                    constructor,
                    pointee,
                } => CanonicalSpecializationTermKind::TargetPointerType {
                    constructor: *constructor,
                    pointee: self.close_term(pointee.term(), context, span)?,
                },
                GenericLIRCompileTimeTermKind::FunctionType {
                    parameters,
                    effects,
                    result_type,
                } => CanonicalSpecializationTermKind::FunctionType {
                    parameters: parameters
                        .iter()
                        .map(|parameter| {
                            Ok(CanonicalFunctionTypeParameter {
                                external_label: parameter.external_label().map(str::to_owned),
                                type_: self.close_term(parameter.type_().term(), context, span)?,
                            })
                        })
                        .collect::<Result<Vec<_>, MonomorphizationPlanningError>>()?,
                    effects: *effects,
                    result_type: self.close_term(result_type.term(), context, span)?,
                },
                GenericLIRCompileTimeTermKind::Specialization {
                    declaration,
                    arguments,
                } => {
                    let (environment, _) =
                        self.close_environment(declaration.environment(), context, span)?;
                    CanonicalSpecializationTermKind::Specialization {
                        declaration: declaration.declaration(),
                        environment,
                        arguments: arguments
                            .iter()
                            .map(|argument| self.close_term(*argument, context, span))
                            .collect::<Result<Vec<_>, _>>()?,
                    }
                }
                GenericLIRCompileTimeTermKind::Binder(_) => unreachable!("handled before its type"),
            };
        Ok(self.intern_term(type_descriptor, kind))
    }

    fn fold_intrinsic(
        &self,
        intrinsic: GenericLIRCompileTimeIntrinsic,
        arguments: &[CanonicalSpecializationTermID],
    ) -> Option<CanonicalSpecializationTermKind> {
        let GenericLIRCompileTimeIntrinsic::AddInteger = intrinsic;
        let [left_id, right_id] = arguments else {
            return None;
        };
        let left = &self.terms[left_id.index];
        let right = &self.terms[right_id.index];
        let (
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::SignedInteger {
                    type_: left_type,
                    bit_width: left_width,
                    value: left_value,
                },
            ),
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::SignedInteger {
                    type_: right_type,
                    bit_width: right_width,
                    value: right_value,
                },
            ),
        ) = (&left.kind, &right.kind)
        else {
            return None;
        };
        if left_type != right_type || left_width != right_width {
            return None;
        }
        let value = left_value.checked_add(*right_value)?;
        signed_value_fits(value, *left_width).then_some({
            CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::SignedInteger {
                type_: *left_type,
                bit_width: *left_width,
                value,
            })
        })
    }

    /// Proves that a closed compile-time term has an ordinary runtime encoding.
    ///
    /// The current native slice deliberately recognizes only `Int32`. Keeping
    /// this test beside canonical closure means an intrinsic such as integer
    /// addition is folded before representability is decided, while residual
    /// symbolic structure is rejected before a partial runtime draft exists.
    fn plan_runtime_materialization(
        &self,
        source_term: CanonicalSpecializationTermID,
        result_type: CanonicalSpecializationTermID,
        span: Option<Span>,
    ) -> Result<PlannedRuntimeMaterialization, MonomorphizationPlanningError> {
        let term = self
            .terms
            .get(source_term.index)
            .filter(|_| source_term.owner == self.id)
            .expect("a runtime materialization term belongs to its plan");
        let result_is_int32 = matches!(
            self.terms
                .get(result_type.index)
                .filter(|_| result_type.owner == self.id)
                .expect("a runtime materialization result type belongs to its plan")
                .kind(),
            CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::BuiltinType(
                GenericLIRBuiltinType::Int32
            ))
        );
        let classifier_matches_result =
            term.type_descriptor() == CanonicalSpecializationTermType::Known(result_type);
        let materialization = match term.kind() {
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::SignedInteger {
                    type_,
                    bit_width: 32,
                    value,
                },
            ) if result_is_int32 && classifier_matches_result && *type_ == result_type => {
                i32::try_from(*value)
                    .ok()
                    .map(|value| PlannedRuntimeMaterialization::Int32 { source_term, value })
            }
            _ => None,
        };
        materialization.ok_or_else(|| {
            self.diagnostic(
                "native specialization cannot materialize this compile-time value",
                span,
                "this value has no supported runtime representation",
            )
        })
    }

    fn close_evidence(
        &mut self,
        evidence: GenericLIREvidence,
        context: &ClosingContext,
        span: Option<Span>,
    ) -> Result<CanonicalSpecializationWitnessID, MonomorphizationPlanningError> {
        match evidence {
            GenericLIREvidence::Concrete(witness) => self.close_witness(witness, context, span),
            GenericLIREvidence::Abstract(reference) => context
                .evidence
                .get(&reference.requirement())
                .copied()
                .ok_or_else(|| {
                    self.diagnostic(
                        "native specialization requires concrete conformance evidence",
                        span,
                        "this reachable specialization retains abstract evidence",
                    )
                }),
        }
    }

    fn close_proposition(
        &mut self,
        proposition_id: crate::GenericLIRProtocolPropositionID,
        context: &ClosingContext,
        span: Option<Span>,
    ) -> Result<CanonicalProtocolProposition, MonomorphizationPlanningError> {
        let proposition = self
            .program
            .protocol_proposition(proposition_id)
            .expect("protocol proposition belongs to its generic LIR program");
        Ok(CanonicalProtocolProposition {
            constructor: proposition.constructor(),
            arguments: proposition
                .arguments()
                .iter()
                .map(|argument| self.close_term(*argument, context, span))
                .collect::<Result<Vec<_>, _>>()?,
        })
    }

    fn close_witness(
        &mut self,
        witness_id: GenericLIRConformanceWitnessID,
        context: &ClosingContext,
        span: Option<Span>,
    ) -> Result<CanonicalSpecializationWitnessID, MonomorphizationPlanningError> {
        let witness = self
            .program
            .conformance_witness(witness_id)
            .expect("conformance witness belongs to its generic LIR program");
        let proposition = self.close_proposition(witness.proposition(), context, span)?;
        let implementation = witness.implementation();
        let (implementation_environment, implementation_context) =
            self.close_environment(implementation.environment(), context, span)?;
        let mut requirements = Vec::with_capacity(witness.requirements().len());
        for mapping in witness.requirements() {
            let requirement = mapping.requirement();
            let (requirement_environment, _) =
                self.close_environment(requirement.environment(), &implementation_context, span)?;
            let requirement = CanonicalDeclarationReference {
                declaration: requirement.declaration(),
                environment: requirement_environment,
            };
            let implementation = match mapping.implementation() {
                GenericLIRRequirementImplementationReference::Function(reference) => {
                    let (environment, _) = self.close_environment(
                        reference.environment(),
                        &implementation_context,
                        span,
                    )?;
                    CanonicalRequirementImplementationReference::Function {
                        template: reference.template(),
                        environment,
                    }
                }
                GenericLIRRequirementImplementationReference::Generic(reference) => {
                    let (environment, _) = self.close_environment(
                        reference.environment(),
                        &implementation_context,
                        span,
                    )?;
                    CanonicalRequirementImplementationReference::Generic {
                        generic: reference.generic(),
                        environment,
                    }
                }
                GenericLIRRequirementImplementationReference::ForeignFunction(foreign) => {
                    CanonicalRequirementImplementationReference::ForeignFunction(foreign)
                }
                GenericLIRRequirementImplementationReference::TargetOperation(operation) => {
                    CanonicalRequirementImplementationReference::TargetOperation(operation)
                }
                GenericLIRRequirementImplementationReference::KernelIntrinsic(intrinsic) => {
                    CanonicalRequirementImplementationReference::KernelIntrinsic(intrinsic)
                }
            };
            requirements.push(CanonicalRequirementWitness {
                requirement,
                implementation,
            });
        }
        let key = CanonicalWitnessKey {
            source: witness_id,
            proposition,
            implementation: implementation.implementation(),
            implementation_environment,
            requirements,
        };
        Ok(self.intern_witness(key))
    }

    fn intern_term(
        &mut self,
        type_descriptor: CanonicalSpecializationTermType,
        kind: CanonicalSpecializationTermKind,
    ) -> CanonicalSpecializationTermID {
        if let Some(existing) = self.term_interning.get(&(type_descriptor, kind.clone())) {
            return *existing;
        }
        let id = CanonicalSpecializationTermID::new(self.id, self.terms.len());
        self.terms.push(CanonicalSpecializationTerm {
            id,
            type_descriptor,
            kind: kind.clone(),
        });
        self.term_interning.insert((type_descriptor, kind), id);
        id
    }

    fn intern_environment(
        &mut self,
        kind: CanonicalSpecializationEnvironmentKind,
    ) -> CanonicalSpecializationEnvironmentID {
        if let Some(existing) = self.environment_interning.get(&kind) {
            return *existing;
        }
        let id = CanonicalSpecializationEnvironmentID::new(self.id, self.environments.len());
        self.environments.push(CanonicalSpecializationEnvironment {
            id,
            kind: kind.clone(),
        });
        self.environment_interning.insert(kind, id);
        id
    }

    fn intern_witness(&mut self, key: CanonicalWitnessKey) -> CanonicalSpecializationWitnessID {
        if let Some(existing) = self.witness_interning.get(&key) {
            return *existing;
        }
        let id = CanonicalSpecializationWitnessID::new(self.id, self.witnesses.len());
        self.witnesses.push(CanonicalSpecializationWitness {
            id,
            source: key.source,
            proposition: key.proposition.clone(),
            implementation: key.implementation,
            implementation_environment: key.implementation_environment,
            requirements: key.requirements.clone(),
        });
        self.witness_interning.insert(key, id);
        id
    }

    fn diagnostic(
        &self,
        message: &str,
        span: Option<Span>,
        label: &str,
    ) -> MonomorphizationPlanningError {
        let span = span.expect("reachable source generic LIR has a diagnostic anchor");
        MonomorphizationPlanningError {
            diagnostics: vec![Diagnostic::new(
                Severity::Error,
                message,
                Label::new(span, label),
            )],
        }
    }

    /// Formats the two namespaces that identify one foreign callable to a reader.
    ///
    /// The Lace binding explains which declaration semantic checking selected;
    /// the exact external symbol explains which native entity that declaration
    /// will eventually invoke. Keeping this resolution in one place makes
    /// direct-call and witness-target diagnostics describe the same identity.
    fn foreign_function_diagnostic_identity(
        &self,
        foreign: GenericLIRForeignFunctionDeclarationID,
    ) -> String {
        let foreign = self
            .program
            .foreign_function_declaration(foreign)
            .expect("a reachable foreign callable belongs to its generic LIR program");
        let declaration = self
            .program
            .declaration(foreign.declaration())
            .expect("a foreign declaration record retains its declaration content");
        let binding = self
            .program
            .binding(declaration.binding())
            .expect("foreign declaration content retains its logical binding");
        let name = binding
            .name()
            .text()
            .expect("a foreign function has a source-level binding name");
        let symbol = foreign.linkage().symbol();
        format!("foreign function `{name}` (symbol `{symbol}`)")
    }

    /// Returns the authenticated qualified name of one reachable target operation.
    fn target_operation_diagnostic_name(
        &self,
        operation: GenericLIRTargetOperationDeclarationID,
    ) -> &'static str {
        self.program
            .target_operation_declaration(operation)
            .expect("a reachable target operation belongs to its generic LIR program")
            .kind()
            .qualified_name()
    }

    /// Builds one source-anchored diagnostic for the deferred later implementation boundary.
    fn external_call_capability_diagnostic(
        &self,
        message: &str,
        source_span: Option<Span>,
        label: String,
    ) -> Diagnostic {
        let span = source_span.expect("reachable source generic LIR has a diagnostic anchor");
        Diagnostic::new(Severity::Error, message, Label::new(span, label))
            .with_note("monomorphic external-call sealing is deferred to later implementation")
    }

    /// Builds the deferred-lowering diagnostic for one reachable foreign call.
    fn foreign_function_call_diagnostic(
        &self,
        foreign: GenericLIRForeignFunctionDeclarationID,
        source_span: Option<Span>,
    ) -> Diagnostic {
        let identity = self.foreign_function_diagnostic_identity(foreign);
        self.external_call_capability_diagnostic(
            "native specialization cannot seal foreign function calls yet",
            source_span,
            format!(
                "this reachable call to {identity} requires monomorphic external-call lowering"
            ),
        )
    }

    /// Builds the deferred-lowering diagnostic for one target operation call.
    fn target_operation_call_diagnostic(
        &self,
        operation: GenericLIRTargetOperationDeclarationID,
        source_span: Option<Span>,
    ) -> Diagnostic {
        let name = self.target_operation_diagnostic_name(operation);
        self.external_call_capability_diagnostic(
            "native specialization cannot seal target-operation calls yet",
            source_span,
            format!(
                "this reachable call to `{name}` requires monomorphic target-operation lowering"
            ),
        )
    }

    /// Diagnoses a reachable witness entry whose selected target is foreign.
    fn foreign_requirement_implementation_diagnostic(
        &self,
        foreign: GenericLIRForeignFunctionDeclarationID,
        source_span: Option<Span>,
    ) -> MonomorphizationPlanningError {
        let identity = self.foreign_function_diagnostic_identity(foreign);
        MonomorphizationPlanningError {
            diagnostics: vec![self.external_call_capability_diagnostic(
                "native specialization cannot seal a foreign-function protocol requirement implementation",
                source_span,
                format!(
                    "this call makes conformance evidence selecting {identity} reachable"
                ),
            )],
        }
    }

    /// Diagnoses a reachable witness entry whose selected target is target-provided.
    fn target_operation_requirement_implementation_diagnostic(
        &self,
        operation: GenericLIRTargetOperationDeclarationID,
        source_span: Option<Span>,
    ) -> MonomorphizationPlanningError {
        let name = self.target_operation_diagnostic_name(operation);
        MonomorphizationPlanningError {
            diagnostics: vec![self.external_call_capability_diagnostic(
                "native specialization cannot seal a target-operation protocol requirement implementation",
                source_span,
                format!(
                    "this call makes conformance evidence selecting target operation `{name}` reachable"
                ),
            )],
        }
    }
}

impl MonomorphizationPlan {
    fn assert_structural_invariants(&self, program: &GenericLIRProgram) {
        assert_eq!(
            self.target_description,
            program.target_description(),
            "a specialization plan retains its generic program's selected target"
        );
        assert!(matches!(
            self.environment(self.empty_environment)
                .expect("the empty environment belongs to its plan")
                .kind(),
            CanonicalSpecializationEnvironmentKind::Empty
        ));
        for (index, instance) in self.instances.iter().enumerate() {
            assert_eq!(
                instance.id,
                PlannedFunctionInstanceID::new(self.id, index),
                "planned instance identity matches its arena slot"
            );
            program
                .function(instance.key.template)
                .expect("a specialization key names a program-owned template");
            self.environment(instance.key.environment)
                .expect("a specialization key names a plan-owned environment");
            match instance.origin {
                PlannedFunctionOrigin::Root { .. } => {}
                PlannedFunctionOrigin::Call { caller, .. } => {
                    self.instance(caller)
                        .expect("a call-discovered instance retains its planned caller");
                }
                PlannedFunctionOrigin::Evidence {
                    consumer, witness, ..
                } => {
                    self.instance(consumer)
                        .expect("an evidence-discovered instance retains its consumer");
                    self.witness(witness)
                        .expect("an evidence-discovered instance retains its closed witness");
                }
            }
            for evidence in &instance.evidence {
                let witness = self
                    .witness(evidence.witness)
                    .expect("planned conformance evidence retains its closed witness");
                assert_eq!(
                    evidence.requirement_targets.len(),
                    witness.requirements.len(),
                    "planned evidence preserves every positional requirement target"
                );
                for target in &evidence.requirement_targets {
                    if let PlannedCallable::Function(target) = target {
                        self.instance(*target)
                            .expect("a planned evidence target belongs to the same graph");
                    }
                }
            }
            for call in &instance.calls {
                assert_eq!(
                    call.instruction.function(),
                    instance.key.template,
                    "a planned call instruction belongs to its source template"
                );
                if let PlannedCallable::Function(target) = call.target {
                    self.instance(target)
                        .expect("a planned call target belongs to the same plan");
                }
            }
            let closure = instance
                .closure
                .as_ref()
                .expect("every planned instance was traversed before publication");
            let function = program
                .function(instance.key.template)
                .expect("a specialization key names a program-owned template");
            assert_eq!(closure.parameter_types.len(), function.parameters().len());
            assert_eq!(closure.blocks.len(), function.blocks().len());
            for (closed, source) in closure.blocks.iter().zip(function.blocks()) {
                assert_eq!(closed.source_block, source.id());
                assert_eq!(closed.parameters.len(), source.parameters().len());
                for (closed, source) in closed.parameters.iter().zip(source.parameters()) {
                    assert_eq!(closed.source_value, source.value());
                    self.term(closed.type_)
                        .expect("a closed block-parameter type belongs to its plan");
                }
                assert_eq!(closed.instructions.len(), source.instructions().len());
                for (closed, source) in closed.instructions.iter().zip(source.instructions()) {
                    assert_eq!(closed.source_result, source.result());
                    self.term(closed.result_type)
                        .expect("a closed result type belongs to its plan");
                    match (source.kind(), &closed.aggregate) {
                        (
                            GenericLIRInstructionKind::ConstructStruct {
                                structure,
                                initializers,
                            },
                            Some(PlannedAggregateOperation::Construct {
                                structure: planned,
                                fields,
                            }),
                        ) => {
                            let instance = self
                                .struct_instance(*planned)
                                .expect("a planned construction names a planned nominal instance");
                            assert_eq!(instance.key().source(), *structure);
                            assert_eq!(instance.key().type_(), closed.result_type);
                            assert_eq!(fields.len(), initializers.len());
                            assert!(fields
                                .iter()
                                .zip(initializers)
                                .all(|(field, initializer)| *field == initializer.field()));
                        }
                        (
                            GenericLIRInstructionKind::ProjectField { field, .. },
                            Some(PlannedAggregateOperation::Project {
                                structure,
                                field: planned_field,
                            }),
                        )
                        | (
                            GenericLIRInstructionKind::UpdateField { field, .. },
                            Some(PlannedAggregateOperation::Update {
                                structure,
                                field: planned_field,
                            }),
                        ) => {
                            let instance = self
                                .struct_instance(*structure)
                                .expect("a planned field operation names a nominal instance");
                            assert_eq!(instance.key().source(), field.structure());
                            assert_eq!(*planned_field, *field);
                            match source.kind() {
                                GenericLIRInstructionKind::ProjectField { .. } => {
                                    let closed_field = &instance.fields()[field.ordinal()];
                                    assert_eq!(closed_field.source(), *field);
                                    assert_eq!(closed_field.type_(), closed.result_type);
                                }
                                GenericLIRInstructionKind::UpdateField { .. } => {
                                    assert_eq!(instance.key().type_(), closed.result_type);
                                }
                                _ => unreachable!("the combined arm accepts field operations"),
                            }
                        }
                        (
                            GenericLIRInstructionKind::ConstructStruct { .. }
                            | GenericLIRInstructionKind::ProjectField { .. }
                            | GenericLIRInstructionKind::UpdateField { .. },
                            None,
                        ) => panic!("every aggregate instruction has one planned nominal closure"),
                        (_, Some(_)) => {
                            panic!("only aggregate instructions carry a planned nominal closure")
                        }
                        (_, None) => {}
                    }
                    if let Some(PlannedRuntimeMaterialization::Int32 { source_term, .. }) =
                        closed.materialization
                    {
                        self.term(source_term)
                            .expect("a planned runtime value retains a plan-owned source term");
                    }
                }
            }
        }
        for (index, structure) in self.structs.iter().enumerate() {
            assert_eq!(
                structure.id,
                PlannedStructInstanceID::new(self.id, index),
                "planned nominal identity matches its arena slot"
            );
            let source = program
                .struct_definition(structure.key.source)
                .expect("a planned nominal key names a generic-LIR definition");
            let term = self
                .term(structure.key.type_)
                .expect("a planned nominal key retains a plan-owned type term");
            assert!(matches!(
                term.kind(),
                CanonicalSpecializationTermKind::Concrete(
                    CanonicalSpecializationValue::NominalStructType(id)
                ) if *id == source.id()
            ));
            let fields = structure
                .fields
                .as_ref()
                .expect("every planned nominal instance was closed before publication");
            assert_eq!(fields.len(), source.fields().len());
            for (closed, source_field) in fields.iter().zip(source.fields()) {
                assert_eq!(closed.source, source_field.id());
                self.term(closed.type_)
                    .expect("a planned stored-field type belongs to the same plan");
            }
        }
        for root in &self.roots {
            self.instance(*root)
                .expect("a monomorphization root belongs to its plan");
        }
    }
}

fn signed_value_fits(value: i128, bit_width: u16) -> bool {
    if bit_width == 0 {
        return false;
    }
    if bit_width >= 128 {
        return true;
    }
    let magnitude_bits = u32::from(bit_width - 1);
    let limit = 1_i128 << magnitude_bits;
    (-limit..limit).contains(&value)
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use lace_frontend_test_support::parse_plain_module;
    use lace_sema::{
        check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
        KernelSyntaxInput, KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput,
        ParsedScrapSyntaxInput, SemanticProgramInput, EMBEDDED_KERNEL_SOURCE,
        EMBEDDED_KERNEL_SOURCE_NAME,
    };
    use lace_source::SourceManager;
    use lace_target::{resolve_target, ForeignCallingConvention, Target};

    use super::*;
    use crate::generic_cfg_test_support::{
        block_named, function_named, generic_diamond_program, BlockPresentation,
    };

    const C_SOURCE: &str = "target(c_int) type Int;\n\
                            target(c_size) type Size;\n\
                            target(c_raw_pointer) type RawPtr;\n\
                            target(c_pointer) type Ptr<T>;\n\
                            target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";

    #[test]
    fn reachable_bodyless_calls_form_one_evaluation_order_diagnostic_batch() {
        let Some(program) = lower_with_c(
            "import C\n\
             foreign(\"C\", symbol: \"inner_symbol\") unsafe func inner();\n\
             foreign(\"C\", symbol: \"outer_symbol\") unsafe func outer(value: Unit);\n\
             foreign(\"C\", symbol: \"consume_symbol\") unsafe func consume(value: C.Int);\n\
             func nested() -> Unit {\n\
                 return unsafe outer(unsafe inner())\n\
             }\n\
             func main() -> Int32 {\n\
                 unsafe consume(0)\n\
                 let _ = C.equal(left: 0, right: 0)\n\
                 return 0\n\
             }\n",
        ) else {
            return;
        };

        let error = plan_monomorphic_specializations(&program)
            .expect_err("the atomic plan should stop at its bodyless-call capability boundary");
        let diagnostics = error.diagnostics();
        assert_eq!(
            diagnostics.len(),
            4,
            "planning should report every reachable source call before returning"
        );
        let expected = [
            (
                "native specialization cannot seal foreign function calls yet",
                "this reachable call to foreign function `inner` (symbol `inner_symbol`) requires monomorphic external-call lowering",
            ),
            (
                "native specialization cannot seal foreign function calls yet",
                "this reachable call to foreign function `outer` (symbol `outer_symbol`) requires monomorphic external-call lowering",
            ),
            (
                "native specialization cannot seal foreign function calls yet",
                "this reachable call to foreign function `consume` (symbol `consume_symbol`) requires monomorphic external-call lowering",
            ),
            (
                "native specialization cannot seal target-operation calls yet",
                "this reachable call to `C.equal` requires monomorphic target-operation lowering",
            ),
        ];
        for (diagnostic, (message, label)) in diagnostics.iter().zip(expected) {
            assert_eq!(diagnostic.message(), message);
            assert_eq!(diagnostic.primary().message(), label);
            assert_eq!(
                diagnostic
                    .notes()
                    .iter()
                    .map(|note| note.message())
                    .collect::<Vec<_>>(),
                ["monomorphic external-call sealing is deferred to later implementation"]
            );
        }
        let starts = diagnostics
            .iter()
            .map(|diagnostic| diagnostic.primary().span().start().offset())
            .collect::<Vec<_>>();
        assert!(
            starts[0] > starts[1],
            "the nested inner call should be diagnosed before its enclosing call even though its token starts later"
        );
        assert!(
            starts[1] < starts[2] && starts[2] < starts[3],
            "independent calls should otherwise retain source instruction order"
        );
    }

    #[test]
    fn an_unreached_generic_bodyless_call_does_not_block_planning() {
        let Some(program) = lower_with_c(
            "import C\n\
             foreign(\"C\", symbol: \"dormant_symbol\") unsafe func dormant_call();\n\
             func dormant<T>(value: T) -> Unit {\n\
                 unsafe dormant_call()\n\
                 return ()\n\
             }\n\
             func main() -> Int32 { return 0 }\n",
        ) else {
            return;
        };

        let plan = plan_monomorphic_specializations(&program)
            .expect("an unreached generic body must not participate in capability validation");
        assert!(plan.instances().iter().all(|instance| {
            let function = program
                .function(instance.key().template())
                .expect("planned templates belong to the source program");
            let declaration = program
                .declaration(function.declaration())
                .expect("function content belongs to the source program");
            program
                .binding(declaration.binding())
                .and_then(|binding| binding.name().text())
                != Some("dormant")
        }));
    }

    #[test]
    fn one_source_call_is_diagnosed_once_across_reachable_specializations() {
        let Some(program) = lower_with_c(
            "import C\n\
             foreign(\"C\", symbol: \"shared_symbol\") unsafe func shared_call();\n\
             func relay<T>(value: T) -> T {\n\
                 unsafe shared_call()\n\
                 return value\n\
             }\n\
             func main() -> Int32 {\n\
                 let _ = relay<Unit>(())\n\
                 let _ = relay<Bool>(true)\n\
                 return 0\n\
             }\n",
        ) else {
            return;
        };

        let error = plan_monomorphic_specializations(&program)
            .expect_err("both relay instances reach the same unsupported source call");
        let [diagnostic] = error.diagnostics() else {
            panic!("specialization multiplicity must not duplicate a source-call diagnostic")
        };
        assert_eq!(
            diagnostic.primary().message(),
            "this reachable call to foreign function `shared_call` (symbol `shared_symbol`) requires monomorphic external-call lowering"
        );
    }

    #[test]
    fn block_parameter_closure_retains_exact_source_identity_and_concrete_type() {
        let program = generic_diamond_program(BlockPresentation::Reversed);
        let select = function_named(&program, "select");
        let join = block_named(select, "join");
        let [source_parameter] = join.parameters() else {
            panic!("the generic select join should have one parameter")
        };
        let plan = plan_monomorphic_specializations(&program).expect("the fixture should plan");
        let select_instances = plan
            .instances()
            .iter()
            .filter(|instance| instance.key().template() == select.id())
            .collect::<Vec<_>>();
        assert_eq!(select_instances.len(), 3);

        let mut closed_types = HashSet::new();
        for instance in select_instances {
            let closure = instance.closure();
            let closed_join = closure
                .blocks
                .iter()
                .find(|block| block.source_block == join.id())
                .expect("the closure should identify the join by its stable ID");
            let [closed_parameter] = closed_join.parameters.as_slice() else {
                panic!("the closed join should retain one parameter")
            };

            assert_eq!(closed_parameter.source_value, source_parameter.value());
            assert_eq!(closed_parameter.type_, closure.return_type);
            let CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::BuiltinType(type_),
            ) = plan
                .term(closed_parameter.type_)
                .expect("the closed parameter type should belong to its plan")
                .kind()
            else {
                panic!("each select instance should close T to a built-in runtime type")
            };
            closed_types.insert(*type_);
        }

        assert_eq!(
            closed_types,
            HashSet::from([
                GenericLIRBuiltinType::Bool,
                GenericLIRBuiltinType::Int32,
                GenericLIRBuiltinType::Unit,
            ])
        );
    }

    #[test]
    fn a_residual_binder_reports_the_reachable_declaration_span() {
        let program = lower("func unresolved<T>(value: T) -> T { return value }\n");
        let (_, function) = generic_function_named(&program, "unresolved");
        let mut planner = Planner::new(&program);
        let error = planner
            .close_term(
                function.parameters()[0].type_().term(),
                &ClosingContext::default(),
                function.source_span(),
            )
            .expect_err("closing a generic template without arguments leaves its binder residual");
        let [diagnostic] = error.diagnostics() else {
            panic!("a residual binder should produce one readiness diagnostic")
        };

        assert_eq!(
            diagnostic.message(),
            "native specialization requires a concrete compile-time argument"
        );
        assert_eq!(diagnostic.primary().span(), function.source_span().unwrap());
    }

    #[test]
    fn residual_abstract_evidence_reports_the_call_that_forwards_it() {
        let program = lower(
            "interface Marker {}\n\
             func inner<T: Marker>(value: T) -> T { return value }\n\
             func outer<U: Marker>(value: U) -> U { return inner(value) }\n\
             func seed(value: Int32) -> Int32 { return value }\n",
        );
        let (outer_generic, outer) = generic_function_named(&program, "outer");
        let [outer_binder] = outer_generic.binders() else {
            panic!("outer should have one type binder")
        };
        let [instruction] = outer.blocks()[0].instructions() else {
            panic!("outer should contain its one forwarded call")
        };
        let GenericLIRInstructionKind::Call {
            callable: GenericLIRCallableReference::Function(call),
            ..
        } = instruction.kind()
        else {
            panic!("outer's instruction should call inner")
        };
        let (_, seed) = direct_function_named(&program, "seed");

        let mut planner = Planner::new(&program);
        let int32 = planner
            .close_term(
                seed.parameters()[0].type_().term(),
                &ClosingContext::default(),
                seed.source_span(),
            )
            .expect("the built-in Int32 term is closed");
        let mut context = ClosingContext::default();
        context.binders.insert(*outer_binder, int32);
        let error = planner
            .close_environment(call.environment(), &context, instruction.source_span())
            .expect_err("the outer requirement has no concrete witness in this test context");
        let [diagnostic] = error.diagnostics() else {
            panic!("residual abstract evidence should produce one readiness diagnostic")
        };

        assert_eq!(
            diagnostic.message(),
            "native specialization requires concrete conformance evidence"
        );
        assert_eq!(
            diagnostic.primary().span(),
            instruction.source_span().unwrap()
        );
    }

    #[test]
    fn source_environment_closure_preserves_every_parent_frame() {
        let mut program = lower(
            "func first<T>(value: T) -> T { return value }\n\
             func second<U>(value: U) -> U { return value }\n\
             func seed(value: Int32) -> Int32 { return value }\n",
        );
        let (first, _) = generic_function_named(&program, "first");
        let first_id = first.id();
        let [first_binder] = first.binders() else {
            panic!("first should have one binder")
        };
        let first_binder = *first_binder;
        let (second, _) = generic_function_named(&program, "second");
        let second_id = second.id();
        let [second_binder] = second.binders() else {
            panic!("second should have one binder")
        };
        let second_binder = *second_binder;
        let (_, seed) = direct_function_named(&program, "seed");
        let int32 = seed.parameters()[0].type_().term();
        let seed_span = seed.source_span();
        let empty = program.empty_environment();

        let parent =
            program.append_test_environment(GenericLIRSubstitutionEnvironmentKind::Frame {
                parent: empty,
                generic: crate::GenericLIRGenericReference::new(first_id, empty),
                arguments: vec![int32],
                evidence: Vec::new(),
            });
        let child = program.append_test_environment(GenericLIRSubstitutionEnvironmentKind::Frame {
            parent,
            generic: crate::GenericLIRGenericReference::new(second_id, parent),
            arguments: vec![int32],
            evidence: Vec::new(),
        });

        let mut planner = Planner::new(&program);
        let (closed_child, context) = planner
            .close_environment(child, &ClosingContext::default(), seed_span)
            .expect("both synthetic source frames contain closed type arguments");
        let CanonicalSpecializationEnvironmentKind::Frame {
            parent: closed_parent,
            arguments: child_arguments,
            ..
        } = &planner.environments[closed_child.index].kind
        else {
            panic!("the closed child should remain a frame")
        };
        let CanonicalSpecializationEnvironmentKind::Frame {
            parent: closed_empty,
            arguments: parent_arguments,
            ..
        } = &planner.environments[closed_parent.index].kind
        else {
            panic!("the closed child should retain its parent frame")
        };

        assert_eq!(*closed_empty, planner.empty_environment);
        assert_eq!(parent_arguments, child_arguments);
        assert_eq!(context.binders[&first_binder], parent_arguments[0]);
        assert_eq!(context.binders[&second_binder], child_arguments[0]);
    }

    fn generic_function_named<'program>(
        program: &'program GenericLIRProgram,
        name: &str,
    ) -> (
        &'program crate::GenericLIRGeneric,
        &'program crate::GenericLIRFunction,
    ) {
        let binding = program
            .bindings()
            .iter()
            .find(|binding| binding.name().text() == Some(name))
            .unwrap_or_else(|| panic!("{name} should have a logical binding"));
        let outer = program
            .declaration(binding.outermost_content())
            .expect("a binding's outer content should resolve");
        let GenericLIRDeclarationKind::Generic(generic_id) = outer.kind() else {
            panic!("{name} should have an outer generic wrapper")
        };
        let generic = program
            .generic(generic_id)
            .expect("the generic wrapper should resolve");
        let inner = program
            .declaration(generic.inner_declaration())
            .expect("the generic's inner declaration should resolve");
        let GenericLIRDeclarationKind::Function(function_id) = inner.kind() else {
            panic!("{name}'s generic wrapper should contain a function")
        };
        (
            generic,
            program
                .function(function_id)
                .expect("the generic function template should resolve"),
        )
    }

    fn direct_function_named<'program>(
        program: &'program GenericLIRProgram,
        name: &str,
    ) -> (
        &'program crate::GenericLIRBinding,
        &'program crate::GenericLIRFunction,
    ) {
        let binding = program
            .bindings()
            .iter()
            .find(|binding| binding.name().text() == Some(name))
            .unwrap_or_else(|| panic!("{name} should have a logical binding"));
        let declaration = program
            .declaration(binding.outermost_content())
            .expect("a binding's direct content should resolve");
        let GenericLIRDeclarationKind::Function(function_id) = declaration.kind() else {
            panic!("{name} should be a direct function")
        };
        (
            binding,
            program
                .function(function_id)
                .expect("the direct function should resolve"),
        )
    }

    fn lower(text: &str) -> GenericLIRProgram {
        let fixture = crate::semantic_test_support::StandardKernelModule::parse(
            "specialization-plan-unit.lace",
            text,
        );
        let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
            .expect("the specialization-planning fixture should pass semantic checking");
        crate::lower_checked_program(&checked)
            .expect("the struct-free planning fixture should lower to generic LIR")
    }

    /// Lowers a primary module against the authenticated hosted C component.
    ///
    /// These planner contracts need both external callable kinds in one source
    /// program. Unsupported hosts skip the fixture at the same target gate that
    /// prevents those declarations from entering checked source in production.
    fn lower_with_c(text: &str) -> Option<GenericLIRProgram> {
        let target = resolve_target(Target::Host);
        if target.c_abi().is_none()
            || !target
                .supported_foreign_calling_conventions()
                .contains(&ForeignCallingConvention::C)
        {
            return None;
        }

        let mut sources = SourceManager::new();
        let kernel = parse_plain_module(
            &mut sources,
            EMBEDDED_KERNEL_SOURCE_NAME,
            EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the checked-in kernel should parse");
        let c = parse_plain_module(&mut sources, "specialization-plan-c.lace", C_SOURCE)
            .expect("the complete C target component should parse");
        let primary = parse_plain_module(&mut sources, "specialization-plan-primary.lace", text)
            .expect("the specialization-planning source should parse");
        let c_chunks = [ModuleSyntaxInput::new(0, c.module())];
        let primary_chunks = [ModuleSyntaxInput::new(1, primary.module())];
        let environment_modules = [EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        )];
        let known_modules = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
        let available_modules = [EnvironmentModuleRole::C];
        let checked = check_semantic_program(
            KernelSyntaxInput::new(kernel.module()),
            SemanticProgramInput::new(
                None,
                &environment_modules,
                LogicalModuleSyntaxInput::new("application", &primary_chunks),
                ParsedScrapSyntaxInput::empty(),
            )
            .with_known_environment_modules(&known_modules)
            .with_available_environment_modules(&available_modules),
        )
        .expect("the external-call planning fixture should pass semantic checking");

        Some(
            crate::lower_checked_program(&checked)
                .expect("the external-call planning fixture should lower to generic LIR"),
        )
    }
}
