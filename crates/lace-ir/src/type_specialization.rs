//! Private runtime-graph materialization after specialization planning.
//!
//! Planning answers which template instances exist and closes every type under
//! each instance's substitutions. Materialization performs the deliberately
//! mechanical next step: it gives every planned nominal definition, function,
//! surviving basic block, and runtime value a fresh output-owned identity,
//! retains the concrete evidence supplied by closed frames, copies each
//! specialization-specific source-body subset once, and replaces each source
//! identity with the exact edge chosen by the plan.
//!
//! This representation remains private until the monomorphic boundary is
//! sealed. Reachability planning has already proven runtime materializations
//! representable, so this phase emits ordinary constants and never carries a
//! symbolic compile-time operation into the executable instruction vocabulary.
//!
//! Nominal translation cannot define identities as it encounters fields: a
//! field type can name a definition that appears later. Materialization first
//! predeclares every planned enum and struct identity, then fills complete case
//! inventories and ordered fields. The same rule applies recursively inside
//! functions. Control-flow translation cannot define identities as it
//! encounters blocks: a forward edge names a block that appears later, while a
//! backedge may carry a value defined in a later-presented block.
//! Materialization therefore predeclares the complete surviving block and value
//! identity map for each function before translating any body. Every subsequent
//! operand and destination is an exact lookup, so presentation order never
//! contributes semantic meaning and a pruned source identity cannot leak into
//! output. Logical enum switches additionally consume the planner's selected
//! closed enum instance and stable source-group coordinates, rehoming every
//! surviving owner-qualified source case under that one specialized identity.
//! Nominal definitions also retain the planner's explicit runtime-layout
//! evidence. Complete metadata behind an impossible case therefore remains
//! available without asking the later native backend to realize its potentially
//! recursive storage.
//!
//! Structural tuples and fixed Arrays need no parallel definition arena in
//! this private draft. Their closed canonical terms already identify each
//! result or base type; an Array term retains one concrete nonnegative count
//! and one logical element term. The plan has independently proven which
//! shapes require runtime layout, including the rule that a zero-count Array
//! does not create a physical edge to its element. Materialization copies
//! aggregate operations and the combined child-first structural ledger
//! mechanically, leaving fresh program-owned identities to the sealing
//! boundary. Array index checks additionally consume the planner's
//! specialization-complete bounds decision. Their private vocabulary has no
//! deferred state: every check either carries a concrete in-range index or
//! explicitly requires a runtime guard. Element selection and functional
//! update then reuse that checked SSA value instead of duplicating the bounds
//! decision.
//! Static String values follow the same evidence-preserving path without
//! compile-time evaluation: exact UTF-8 payload/count records and index-bearing
//! bounds evidence are rehomed with their SSA operands. Immutable storage
//! remains an LLVM responsibility.
//!
//! Foreign byte regions follow the same evidence-preserving translation while
//! remaining outside the ordinary value/type vocabulary. Materialization
//! rehomes each discriminated Array-or-String source, start/count operand, proof
//! result, and region-bearing foreign-call edge under draft-owned SSA
//! identities. It copies the planner's known-or-runtime bounds decision
//! mechanically and retains mutable Array regions as hidden whole-Array call
//! outcomes. Native pointer/count expansion, Array scratch storage, and String
//! descriptor projection remain strictly later backend responsibilities.
//!
//! Direct-`inout` state threading is equally mechanical here. Each specialized
//! parameter retains its transfer mode, while a function carries both its
//! source-visible logical result and its closed internal outcome. Because the
//! generic CFG already packages callee state and projects caller writebacks,
//! materialization only rehomes those ordinary tuple operations and values.

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};

use lace_sema::ForeignByteRegionKind;
use lace_source::Span;
use lace_target::TargetDescription;

use crate::{
    CanonicalRequirementImplementationReference, CanonicalSpecializationEnvironmentID,
    CanonicalSpecializationEnvironmentKind, CanonicalSpecializationTermID,
    CanonicalSpecializationTermKind, CanonicalSpecializationTermType, CanonicalSpecializationValue,
    CanonicalSpecializationWitnessID, GenericLIRBlock, GenericLIRBlockID,
    GenericLIRBranchDestination, GenericLIRCallableReference, GenericLIRCompileTimeIntrinsic,
    GenericLIRCompilerOperationDeclarationID, GenericLIRCompilerOperationKind,
    GenericLIRDeclarationID, GenericLIRFieldID, GenericLIRForeignFunctionDeclarationID,
    GenericLIRFunction, GenericLIRFunctionID, GenericLIRIncomingOperand, GenericLIRInstruction,
    GenericLIRInstructionKind, GenericLIRKernelIntrinsic, GenericLIRProgram,
    GenericLIRScalarBoundaryOutcomeEvidence, GenericLIRScalarBoundaryRangeEvidence,
    GenericLIRStoredFieldMutability, GenericLIRStructID, GenericLIRTerminatorKind,
    GenericLIRValueID, LIRCallAuthorization, LIRCallableEffects, LIRForeignABILoweringSignature,
    LIRForeignSymbolContract, LIRParameterPassingMode, LIRStaticUTF8Value, LIRStringBoundsEvidence,
    MonomorphizationPlan, PlannedAggregateOperation, PlannedArrayBoundsEvidence,
    PlannedBlockClosure, PlannedCallable, PlannedCompilerOperationID, PlannedEnumInstanceID,
    PlannedEnumSwitchCaseGroup, PlannedExternalCallable, PlannedExternalCallableOrigin,
    PlannedForeignByteRegionBoundsEvidence, PlannedForeignFunctionID, PlannedForeignParameterType,
    PlannedForeignSymbolContractID, PlannedFunctionClosure, PlannedFunctionInstance,
    PlannedFunctionInstanceID, PlannedFunctionOrigin, PlannedIncomingOperand,
    PlannedInstructionClosure, PlannedRuntimeMaterialization, PlannedStructInstanceID,
    PlannedTerminatorClosure,
};

#[cfg(test)]
mod external_call_validation_contract;
mod kernel_call_validation;

static NEXT_TYPE_SPECIALIZATION_DRAFT_ID: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct TypeSpecializationDraftID(u64);

/// Identifies one closed nominal enum definition in a specialization draft.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedEnumID {
    owner: TypeSpecializationDraftID,
    index: usize,
}

impl TypeSpecializedEnumID {
    const fn new(owner: TypeSpecializationDraftID, index: usize) -> Self {
        Self { owner, index }
    }

    /// Returns the stable enum arena position within this exact draft.
    pub(crate) const fn index(self) -> usize {
        self.index
    }
}

/// Identifies one case by draft-owned enum and source ordinal.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedEnumCaseID {
    enumeration: TypeSpecializedEnumID,
    ordinal: usize,
}

/// Identifies one payload slot by exact case and source ordinal.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedEnumPayloadSlotID {
    case: TypeSpecializedEnumCaseID,
    ordinal: usize,
}

impl TypeSpecializedEnumPayloadSlotID {
    pub(crate) const fn new(case: TypeSpecializedEnumCaseID, ordinal: usize) -> Self {
        Self { case, ordinal }
    }

    pub(crate) const fn case(self) -> TypeSpecializedEnumCaseID {
        self.case
    }

    pub(crate) const fn ordinal(self) -> usize {
        self.ordinal
    }
}

impl TypeSpecializedEnumCaseID {
    pub(crate) const fn new(enumeration: TypeSpecializedEnumID, ordinal: usize) -> Self {
        Self {
            enumeration,
            ordinal,
        }
    }

    /// Returns the draft-owned nominal enum that owns this case.
    pub(crate) const fn enumeration(self) -> TypeSpecializedEnumID {
        self.enumeration
    }

    /// Returns the flattened source declaration position within the owner.
    pub(crate) const fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// Identifies one reachable function instance in a specialization draft.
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

/// Identifies one reachable bodyless foreign declaration in a specialization draft.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedForeignFunctionID {
    owner: TypeSpecializationDraftID,
    index: usize,
}

impl TypeSpecializedForeignFunctionID {
    const fn new(owner: TypeSpecializationDraftID, index: usize) -> Self {
        Self { owner, index }
    }

    /// Returns this declaration's stable arena slot within its owning draft.
    pub(crate) const fn index(self) -> usize {
        self.index
    }
}

/// Identifies one reachable authenticated compiler operation in a draft.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedCompilerOperationID {
    owner: TypeSpecializationDraftID,
    index: usize,
}

impl TypeSpecializedCompilerOperationID {
    const fn new(owner: TypeSpecializationDraftID, index: usize) -> Self {
        Self { owner, index }
    }

    /// Returns this operation's stable arena slot within its owning draft.
    pub(crate) const fn index(self) -> usize {
        self.index
    }
}

/// Identifies one canonical exact-symbol contract in a draft.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedForeignSymbolContractID {
    owner: TypeSpecializationDraftID,
    index: usize,
}

impl TypeSpecializedForeignSymbolContractID {
    const fn new(owner: TypeSpecializationDraftID, index: usize) -> Self {
        Self { owner, index }
    }

    /// Returns this contract's stable arena slot within its owning draft.
    pub(crate) const fn index(self) -> usize {
        self.index
    }
}

/// Identifies one closed nominal definition in a specialization draft.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedStructID {
    owner: TypeSpecializationDraftID,
    index: usize,
}

impl TypeSpecializedStructID {
    const fn new(owner: TypeSpecializationDraftID, index: usize) -> Self {
        Self { owner, index }
    }
}

/// The canonical memberwise constructor derived from one nominal definition.
///
/// The current language subset has exactly one such constructor per struct, so
/// a typed wrapper preserves constructor meaning without a redundant arena.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedStructConstructorID(TypeSpecializedStructID);

impl TypeSpecializedStructConstructorID {
    const fn new(structure: TypeSpecializedStructID) -> Self {
        Self(structure)
    }

    pub(crate) const fn structure(self) -> TypeSpecializedStructID {
        self.0
    }
}

/// An owner-qualified stored-field identity in the specialization draft.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedFieldID {
    structure: TypeSpecializedStructID,
    ordinal: usize,
}

impl TypeSpecializedFieldID {
    const fn new(structure: TypeSpecializedStructID, ordinal: usize) -> Self {
        Self { structure, ordinal }
    }

    pub(crate) const fn structure(self) -> TypeSpecializedStructID {
        self.structure
    }

    pub(crate) const fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// A basic-block identity scoped to one exact specialized function instance.
///
/// Its index is copied from the corresponding generic block's stable index; it
/// never denotes a position in a block presentation vector.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedBlockID {
    function: TypeSpecializedFunctionID,
    index: usize,
}

impl TypeSpecializedBlockID {
    const fn new(function: TypeSpecializedFunctionID, index: usize) -> Self {
        Self { function, index }
    }

    /// Returns the exact specialized function that owns this block.
    pub(crate) const fn function(self) -> TypeSpecializedFunctionID {
        self.function
    }

    /// Returns the source block's stable index within the owning function.
    pub(crate) const fn index(self) -> usize {
        self.index
    }
}

/// A runtime SSA value scoped to one exact specialized function instance.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct TypeSpecializedValueID {
    function: TypeSpecializedFunctionID,
    index: usize,
}

impl TypeSpecializedValueID {
    const fn new(function: TypeSpecializedFunctionID, index: usize) -> Self {
        Self { function, index }
    }

    /// Returns the source value's stable index within the owning function.
    pub(crate) const fn index(self) -> usize {
        self.index
    }

    /// Returns the exact specialized function that owns this SSA value.
    pub(crate) const fn function(self) -> TypeSpecializedFunctionID {
        self.function
    }
}

/// A runtime type already closed under one function instance's substitutions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedType(CanonicalSpecializationTermID);

impl TypeSpecializedType {
    /// Wraps one planner-proven closed runtime type for draft materialization.
    pub(crate) const fn new(term: CanonicalSpecializationTermID) -> Self {
        Self(term)
    }

    /// Returns the plan-owned canonical term that denotes this runtime type.
    pub(crate) const fn term(self) -> CanonicalSpecializationTermID {
        self.0
    }
}

/// The private, still-plan-backed graph from which monomorphic LIR is sealed.
pub(crate) struct TypeSpecializationDraft<'input> {
    id: TypeSpecializationDraftID,
    pub(crate) target_description: TargetDescription,
    pub(crate) source: &'input GenericLIRProgram,
    pub(crate) plan: &'input MonomorphizationPlan,
    pub(crate) roots: Vec<TypeSpecializedFunctionID>,
    pub(crate) foreign_functions: Vec<TypeSpecializedForeignFunction>,
    pub(crate) compiler_operations: Vec<TypeSpecializedCompilerOperation>,
    pub(crate) foreign_symbol_contracts: Vec<TypeSpecializedForeignSymbolContract>,
    pub(crate) external_callables: Vec<TypeSpecializedExternalCallable>,
    pub(crate) enums: Vec<TypeSpecializedEnumDefinition>,
    pub(crate) structs: Vec<TypeSpecializedStructDefinition>,
    pub(crate) functions: Vec<TypeSpecializedFunction>,
}

impl TypeSpecializationDraft<'_> {
    /// Resolves a function ID only when it belongs to this exact draft.
    pub(crate) fn function(
        &self,
        id: TypeSpecializedFunctionID,
    ) -> Option<&TypeSpecializedFunction> {
        (id.owner == self.id)
            .then(|| self.functions.get(id.index))
            .flatten()
    }

    /// Resolves a foreign declaration only in this exact draft.
    pub(crate) fn foreign_function(
        &self,
        id: TypeSpecializedForeignFunctionID,
    ) -> Option<&TypeSpecializedForeignFunction> {
        (id.owner == self.id)
            .then(|| self.foreign_functions.get(id.index))
            .flatten()
            .filter(|foreign| foreign.id == id)
    }

    /// Resolves a compiler operation only in this exact draft.
    pub(crate) fn compiler_operation(
        &self,
        id: TypeSpecializedCompilerOperationID,
    ) -> Option<&TypeSpecializedCompilerOperation> {
        (id.owner == self.id)
            .then(|| self.compiler_operations.get(id.index))
            .flatten()
            .filter(|operation| operation.id == id)
    }

    /// Resolves a canonical exact-symbol contract only in this exact draft.
    pub(crate) fn foreign_symbol_contract(
        &self,
        id: TypeSpecializedForeignSymbolContractID,
    ) -> Option<&TypeSpecializedForeignSymbolContract> {
        (id.owner == self.id)
            .then(|| self.foreign_symbol_contracts.get(id.index))
            .flatten()
            .filter(|contract| contract.id == id)
    }

    /// Resolves a nominal identity only within this exact draft.
    pub(crate) fn struct_definition(
        &self,
        id: TypeSpecializedStructID,
    ) -> Option<&TypeSpecializedStructDefinition> {
        (id.owner == self.id)
            .then(|| self.structs.get(id.index))
            .flatten()
    }

    /// Resolves an enum identity only within this exact specialization draft.
    pub(crate) fn enum_definition(
        &self,
        id: TypeSpecializedEnumID,
    ) -> Option<&TypeSpecializedEnumDefinition> {
        (id.owner == self.id)
            .then(|| self.enums.get(id.index))
            .flatten()
            .filter(|enumeration| enumeration.id == id)
    }

    /// Resolves the planned enum instance denoted by one closed draft type.
    ///
    /// A closed nominal type is first authenticated through the plan; its
    /// planned arena position then selects the exact rehomed definition.
    pub(crate) fn enum_definition_for_type(
        &self,
        type_: TypeSpecializedType,
    ) -> Option<&TypeSpecializedEnumDefinition> {
        let planned = self.plan.enum_instance_for_type(type_.term())?;
        self.enums.get(planned.id().index())
    }

    /// Resolves one owner-qualified case through its exact draft enum.
    pub(crate) fn enum_case(
        &self,
        id: TypeSpecializedEnumCaseID,
    ) -> Option<&TypeSpecializedEnumCase> {
        self.enum_definition(id.enumeration())?.case(id)
    }

    /// Resolves one exact payload position through its draft-owned enum.
    pub(crate) fn enum_payload_slot(
        &self,
        id: TypeSpecializedEnumPayloadSlotID,
    ) -> Option<&TypeSpecializedEnumPayloadSlot> {
        self.enum_definition(id.case().enumeration())?
            .payload_slot(id)
    }

    /// Resolves the materialized nominal definition for one closed type.
    pub(crate) fn struct_definition_for_type(
        &self,
        type_: TypeSpecializedType,
    ) -> Option<&TypeSpecializedStructDefinition> {
        let planned = self.plan.struct_instance_for_type(type_.term())?;
        self.structs.get(planned.id().index())
    }

    /// Resolves an owner-qualified field through its exact nominal definition.
    pub(crate) fn stored_field(
        &self,
        id: TypeSpecializedFieldID,
    ) -> Option<&TypeSpecializedStoredField> {
        self.struct_definition(id.structure())?.field(id)
    }
}

/// The first draft-owned graph edge that selected one bodyless callable.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedExternalCallableOrigin {
    Call {
        caller: TypeSpecializedFunctionID,
        instruction: GenericLIRValueID,
        source_span: Option<Span>,
    },
    Evidence {
        consumer: TypeSpecializedFunctionID,
        witness: CanonicalSpecializationWitnessID,
        source_span: Option<Span>,
    },
}

/// One logical parameter in a specialized bodyless callable signature.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedCallableParameter {
    pub(crate) external_label: Option<String>,
    pub(crate) type_: TypeSpecializedType,
}

/// Closed logical category of one specialized foreign parameter.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedForeignParameterType {
    Value(TypeSpecializedType),
    ByteRegion(ForeignByteRegionKind),
}

/// One logical parameter in a specialized foreign signature.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedForeignCallableParameter {
    pub(crate) external_label: Option<String>,
    pub(crate) type_: TypeSpecializedForeignParameterType,
}

/// One reachable foreign declaration with closed logical and ABI contracts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedForeignFunction {
    pub(crate) id: TypeSpecializedForeignFunctionID,
    pub(crate) planned: PlannedForeignFunctionID,
    pub(crate) source: GenericLIRForeignFunctionDeclarationID,
    pub(crate) origin: TypeSpecializedExternalCallableOrigin,
    pub(crate) display_name: String,
    pub(crate) declaration_span: Span,
    pub(crate) parameters: Vec<TypeSpecializedForeignCallableParameter>,
    pub(crate) effects: LIRCallableEffects,
    pub(crate) return_type: TypeSpecializedType,
    pub(crate) linkage: TypeSpecializedForeignLinkage,
    pub(crate) abi_lowering_signature: LIRForeignABILoweringSignature,
}

/// Source linkage evidence joined to one canonical draft symbol contract.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedForeignLinkage {
    pub(crate) symbol_contract: TypeSpecializedForeignSymbolContractID,
    pub(crate) clause_span: Span,
    pub(crate) calling_convention_span: Span,
    pub(crate) symbol_span: Span,
}

/// One reachable authenticated compiler operation with a closed signature.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedCompilerOperation {
    pub(crate) id: TypeSpecializedCompilerOperationID,
    pub(crate) planned: PlannedCompilerOperationID,
    pub(crate) source: GenericLIRCompilerOperationDeclarationID,
    pub(crate) origin: TypeSpecializedExternalCallableOrigin,
    pub(crate) kind: GenericLIRCompilerOperationKind,
    pub(crate) declaration_span: Span,
    pub(crate) parameters: Vec<TypeSpecializedCallableParameter>,
    pub(crate) effects: LIRCallableEffects,
    pub(crate) return_type: TypeSpecializedType,
    pub(crate) scalar_outcome: Option<GenericLIRScalarBoundaryOutcomeEvidence>,
    pub(crate) scalar_range: Option<GenericLIRScalarBoundaryRangeEvidence>,
}

/// One canonical reachable exact-symbol contract in first-use order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedForeignSymbolContract {
    pub(crate) id: TypeSpecializedForeignSymbolContractID,
    pub(crate) planned: PlannedForeignSymbolContractID,
    pub(crate) contract: LIRForeignSymbolContract,
    pub(crate) first_declaration: TypeSpecializedForeignFunctionID,
}

/// One reachable, closed nominal enum definition.
///
/// The record joins the source definition, canonical planned type, and
/// complete ordered case inventory under one draft-owned identity. Its
/// source-complete and runtime-possible case inventories remain distinct. It
/// remains logical: neither this record nor its cases choose physical tag
/// values, widths, or payload storage.
pub(crate) struct TypeSpecializedEnumDefinition {
    /// Fresh identity owned by this specialization draft.
    pub(crate) id: TypeSpecializedEnumID,
    /// Exact reachable instance that authorized materialization.
    pub(crate) planned_instance: PlannedEnumInstanceID,
    /// Generic-LIR definition from which cases and provenance were copied.
    pub(crate) source: crate::GenericLIREnumID,
    /// Canonical closed nominal runtime type in the owning plan.
    pub(crate) type_: TypeSpecializedType,
    /// Complete cases in flattened source declaration order.
    pub(crate) cases: Vec<TypeSpecializedEnumCase>,
    /// Source-ordered subset whose payload products can occur at runtime.
    pub(crate) runtime_possible_cases: Vec<TypeSpecializedEnumCaseID>,
    /// Whether reachable runtime use requires a physical enum carrier.
    pub(crate) requires_runtime_layout: bool,
}

impl TypeSpecializedEnumDefinition {
    /// Resolves a case only when owner, ordinal, and stored identity agree.
    fn case(&self, id: TypeSpecializedEnumCaseID) -> Option<&TypeSpecializedEnumCase> {
        (id.enumeration() == self.id)
            .then(|| self.cases.get(id.ordinal()))
            .flatten()
            .filter(|case| case.id == id)
    }

    fn payload_slot(
        &self,
        id: TypeSpecializedEnumPayloadSlotID,
    ) -> Option<&TypeSpecializedEnumPayloadSlot> {
        let case = self.case(id.case())?;
        case.payload
            .get(id.ordinal())
            .filter(|stored| stored.id == id)
    }
}

/// One complete case rehomed into the specialization draft.
///
/// Source identity and spans remain diagnostic evidence; `id` is the only
/// runtime-semantic case identity at this phase.
pub(crate) struct TypeSpecializedEnumCase {
    /// Draft-owned nominal owner and ordinal.
    pub(crate) id: TypeSpecializedEnumCaseID,
    /// Exact generic-LIR case from which this record was materialized.
    pub(crate) source: crate::GenericLIREnumCaseID,
    /// Source spelling retained for dumps and future diagnostics.
    pub(crate) name: String,
    /// Complete declaration extent, possibly in a distant scrap definition.
    pub(crate) source_span: Span,
    /// Exact written-name extent inside the case declaration.
    pub(crate) name_span: Span,
    /// Complete payload product in declaration and construction order.
    pub(crate) payload: Vec<TypeSpecializedEnumPayloadSlot>,
}

/// One exact payload position closed under its owning enum instance.
pub(crate) struct TypeSpecializedEnumPayloadSlot {
    pub(crate) id: TypeSpecializedEnumPayloadSlotID,
    pub(crate) source: crate::GenericLIREnumPayloadSlotID,
    pub(crate) external_label: Option<String>,
    pub(crate) declaration_evidence_span: Span,
    pub(crate) type_expression_span: Span,
    pub(crate) declared_type: TypeSpecializedType,
}

/// One reachable, closed nominal product definition.
pub(crate) struct TypeSpecializedStructDefinition {
    pub(crate) id: TypeSpecializedStructID,
    pub(crate) planned_instance: PlannedStructInstanceID,
    pub(crate) source: GenericLIRStructID,
    pub(crate) type_: TypeSpecializedType,
    pub(crate) fields: Vec<TypeSpecializedStoredField>,
    /// Whether reachable runtime use requires a physical struct carrier.
    pub(crate) requires_runtime_layout: bool,
}

impl TypeSpecializedStructDefinition {
    fn field(&self, id: TypeSpecializedFieldID) -> Option<&TypeSpecializedStoredField> {
        (id.structure() == self.id)
            .then(|| self.fields.get(id.ordinal()))
            .flatten()
            .filter(|field| field.id == id)
    }
}

/// One logical stored field closed under its owning nominal instance.
pub(crate) struct TypeSpecializedStoredField {
    pub(crate) id: TypeSpecializedFieldID,
    pub(crate) source: GenericLIRFieldID,
    pub(crate) name: String,
    pub(crate) declared_type: TypeSpecializedType,
    pub(crate) mutability: GenericLIRStoredFieldMutability,
}

/// One reachable function whose types, calls, values, and CFG are concrete.
///
/// Blocks remain in generic presentation order, but entry and edges use stable
/// function-owned block IDs. Every type refers to this draft's immutable plan.
pub(crate) struct TypeSpecializedFunction {
    pub(crate) id: TypeSpecializedFunctionID,
    pub(crate) planned_instance: PlannedFunctionInstanceID,
    pub(crate) template: GenericLIRFunctionID,
    pub(crate) origin: PlannedFunctionOrigin,
    pub(crate) source_span: Option<Span>,
    pub(crate) linkage_name: String,
    pub(crate) effects: LIRCallableEffects,
    /// Closed conformance tables with every target rehomed in this draft.
    pub(crate) evidence: Vec<TypeSpecializedConformance>,
    pub(crate) parameters: Vec<TypeSpecializedParameter>,
    pub(crate) logical_result_type: TypeSpecializedType,
    pub(crate) return_type: TypeSpecializedType,
    pub(crate) entry_block_id: TypeSpecializedBlockID,
    pub(crate) blocks: Vec<TypeSpecializedBlock>,
}

/// One closed conformance table whose callable targets belong to this draft.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedConformance {
    pub(crate) witness: CanonicalSpecializationWitnessID,
    pub(crate) requirement_targets: Vec<TypeSpecializedCallable>,
}

impl TypeSpecializedFunction {
    /// Finds one exact block without interpreting its ID as presentation order.
    pub(crate) fn find_block(&self, id: TypeSpecializedBlockID) -> Option<&TypeSpecializedBlock> {
        self.blocks.iter().find(|block| block.id == id)
    }
}

/// One function-entry SSA definition with its closed runtime type.
pub(crate) struct TypeSpecializedParameter {
    pub(crate) value: TypeSpecializedValueID,
    pub(crate) source_declaration: GenericLIRDeclarationID,
    pub(crate) passing_mode: LIRParameterPassingMode,
    pub(crate) type_: TypeSpecializedType,
}

/// One basic block copied from an exact generic block identity.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedBlock {
    pub(crate) id: TypeSpecializedBlockID,
    pub(crate) display_name: Option<String>,
    pub(crate) source_span: Option<Span>,
    pub(crate) parameters: Vec<TypeSpecializedBlockParameter>,
    pub(crate) instructions: Vec<TypeSpecializedInstruction>,
    pub(crate) terminator: TypeSpecializedTerminator,
}

/// One block-entry SSA definition with its closed runtime type.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedBlockParameter {
    pub(crate) value: TypeSpecializedValueID,
    pub(crate) type_: TypeSpecializedType,
    pub(crate) source_span: Option<Span>,
}

/// One typed runtime operation and the SSA value it defines.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedInstruction {
    pub(crate) result: TypeSpecializedValueID,
    pub(crate) result_type: TypeSpecializedType,
    pub(crate) source_span: Option<Span>,
    pub(crate) kind: TypeSpecializedInstructionKind,
}

/// A specialization-complete bounds obligation in the private runtime draft.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedArrayBoundsEvidence {
    /// Planning proved this exact compile-time index lies within the Array.
    KnownInBounds { index: i128 },
    /// Executable lowering must guard the retained runtime index.
    RuntimeGuardRequired,
}

/// One checked index and replacement value in a specialized Array update.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedArrayElementUpdate {
    pub(crate) checked_index: TypeSpecializedValueID,
    pub(crate) value: TypeSpecializedValueID,
}

/// Executable bounds evidence for one specialized foreign byte region.
///
/// Planning has eliminated the generic deferred state. The draft either
/// carries both exact proven bounds or an obligation for native lowering to
/// execute the complete runtime check.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedForeignByteRegionBoundsEvidence {
    /// Both literal operands lie within the closed source extent.
    KnownInBounds { start: i128, count: i128 },
    /// At least one runtime operand requires an executable guard.
    RuntimeGuardRequired,
}

/// One specialization-complete ordinary source for a byte-region operand.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedForeignByteRegionSource {
    /// One by-value fixed Byte Array exposed read-only.
    ReadOnlyArray {
        array_type: TypeSpecializedType,
        value: TypeSpecializedValueID,
    },
    /// One by-value String descriptor exposed read-only.
    ReadOnlyString {
        string_type: TypeSpecializedType,
        value: TypeSpecializedValueID,
    },
    /// One fixed Byte Array republished after native return.
    MutableArray {
        array_type: TypeSpecializedType,
        value: TypeSpecializedValueID,
    },
}

impl TypeSpecializedForeignByteRegionSource {
    /// Returns the native access mode authenticated for this source.
    pub(crate) fn kind(self) -> ForeignByteRegionKind {
        match self {
            Self::ReadOnlyArray { .. } | Self::ReadOnlyString { .. } => {
                ForeignByteRegionKind::ReadOnly
            }
            Self::MutableArray { .. } => ForeignByteRegionKind::Mutable,
        }
    }

    /// Returns the exact rehomed ordinary source value.
    pub(crate) fn value(self) -> TypeSpecializedValueID {
        match self {
            Self::ReadOnlyArray { value, .. }
            | Self::ReadOnlyString { value, .. }
            | Self::MutableArray { value, .. } => value,
        }
    }

    /// Returns the exact specialization-complete source type.
    pub(crate) fn source_type(self) -> TypeSpecializedType {
        match self {
            Self::ReadOnlyArray { array_type, .. } | Self::MutableArray { array_type, .. } => {
                array_type
            }
            Self::ReadOnlyString { string_type, .. } => string_type,
        }
    }
}

/// Rehomes one planned source descriptor without collapsing its discriminant.
fn specialize_foreign_byte_region_source(
    source: crate::GenericLIRForeignByteRegionSource,
    source_type: TypeSpecializedType,
    identities: &InstanceIdentityMap,
) -> TypeSpecializedForeignByteRegionSource {
    match source {
        crate::GenericLIRForeignByteRegionSource::ReadOnlyArray { value, .. } => {
            TypeSpecializedForeignByteRegionSource::ReadOnlyArray {
                array_type: source_type,
                value: identities.get_value(value),
            }
        }
        crate::GenericLIRForeignByteRegionSource::ReadOnlyString { value, .. } => {
            TypeSpecializedForeignByteRegionSource::ReadOnlyString {
                string_type: source_type,
                value: identities.get_value(value),
            }
        }
        crate::GenericLIRForeignByteRegionSource::MutableArray { value, .. } => {
            TypeSpecializedForeignByteRegionSource::MutableArray {
                array_type: source_type,
                value: identities.get_value(value),
            }
        }
    }
}

/// One specialized non-first-class byte-region call operand.
///
/// Every identity has been rehomed into this private draft, but no region value
/// exists: the record remains nested directly in the consuming foreign call.
/// `bounds_check` ties the source and both bounds to their sole dominating
/// authorization proof.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedForeignByteRegionArgument {
    /// Exact evaluated source and storage-specific extent authority.
    pub(crate) source: TypeSpecializedForeignByteRegionSource,
    /// Already-evaluated starting-offset operand.
    pub(crate) start: TypeSpecializedValueID,
    /// Already-evaluated selected-extent operand.
    pub(crate) count: TypeSpecializedValueID,
    /// Sole dominating same-source bounds proof.
    pub(crate) bounds_check: TypeSpecializedValueID,
}

/// One logical operand of a draft-local region-bearing foreign call.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedForeignCallArgument {
    /// One ordinary runtime value operand.
    Value(TypeSpecializedValueID),
    /// One compiler-owned immediate byte-region adapter operand.
    ByteRegion(TypeSpecializedForeignByteRegionArgument),
}

/// One runtime operation with all compile-time types and values resolved.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedInstructionKind {
    /// Materializes the payload-free singleton Unit value.
    UnitConstant,
    /// Materializes one of the two closed Bool values.
    BooleanConstant(bool),
    /// Materializes a mathematical integer under its exact logical result type.
    IntegerConstant(i128),
    /// Materializes one exact immutable static UTF-8 String value.
    StringLiteral(LIRStaticUTF8Value),
    /// Observes a String descriptor's explicit code-unit count.
    StringCodeUnitCount { operand: TypeSpecializedValueID },
    /// Observes one code unit under complete checked bounds evidence.
    StringCodeUnit {
        operand: TypeSpecializedValueID,
        index: TypeSpecializedValueID,
        bounds_evidence: LIRStringBoundsEvidence,
    },
    /// Produces one complete structural tuple from ordered element values.
    ConstructTuple {
        elements: Vec<TypeSpecializedValueID>,
    },
    /// Produces one complete fixed-array value from ordered elements.
    ConstructArray {
        elements: Vec<TypeSpecializedValueID>,
    },
    /// Copies one evaluated element into a closed number of Array places.
    RepeatArray {
        element: TypeSpecializedValueID,
        count: usize,
    },
    /// Produces one closed Array type's cardinality as runtime `Int`.
    ArrayCount {
        array_type: TypeSpecializedType,
        evaluated_base: Option<TypeSpecializedValueID>,
    },
    /// Checks one Array index under specialization-complete bounds evidence.
    CheckArrayIndex {
        array_type: TypeSpecializedType,
        index: TypeSpecializedValueID,
        bounds_evidence: TypeSpecializedArrayBoundsEvidence,
    },
    /// Checks one complete byte interval before a region-bearing foreign call.
    CheckForeignByteRegionBounds {
        /// Complete evaluated source and its extent authority.
        source: TypeSpecializedForeignByteRegionSource,
        /// Already-evaluated starting-offset operand.
        start: TypeSpecializedValueID,
        /// Already-evaluated selected-extent operand.
        count: TypeSpecializedValueID,
        /// Planning-complete proof or executable-guard obligation.
        bounds_evidence: TypeSpecializedForeignByteRegionBoundsEvidence,
    },
    /// Selects one Array element through a same-Array checked index.
    SelectArrayElement {
        array_type: TypeSpecializedType,
        base: TypeSpecializedValueID,
        checked_index: TypeSpecializedValueID,
    },
    /// Functionally replaces one or more disjoint Array elements.
    UpdateArrayElements {
        array_type: TypeSpecializedType,
        base: TypeSpecializedValueID,
        updates: Vec<TypeSpecializedArrayElementUpdate>,
    },
    /// Selects one logical element by its structural position.
    ProjectTupleElement {
        base: TypeSpecializedValueID,
        ordinal: usize,
    },
    /// Functionally replaces one structural tuple element.
    UpdateTupleElement {
        base: TypeSpecializedValueID,
        ordinal: usize,
        value: TypeSpecializedValueID,
    },
    /// Creates a value with one operand for every logical stored field.
    ConstructStruct {
        constructor: TypeSpecializedStructConstructorID,
        initializers: Vec<TypeSpecializedStructFieldInitializer>,
    },
    /// Creates one exact nominal case from its complete payload product.
    ConstructEnumCase {
        case: TypeSpecializedEnumCaseID,
        initializers: Vec<TypeSpecializedEnumPayloadInitializer>,
    },
    /// Reads one exact owner-qualified field from an aggregate value.
    ProjectField {
        base: TypeSpecializedValueID,
        field: TypeSpecializedFieldID,
    },
    /// Functionally replaces one exact stored field in an aggregate value.
    UpdateField {
        base: TypeSpecializedValueID,
        field: TypeSpecializedFieldID,
        value: TypeSpecializedValueID,
    },
    /// Invokes the exact target selected by specialization planning.
    Call {
        callable: TypeSpecializedCallable,
        arguments: Vec<TypeSpecializedValueID>,
        authorization: LIRCallAuthorization,
    },
    /// Invokes one exact foreign declaration with at least one byte region.
    ForeignCall {
        /// Exact bodyless foreign declaration selected by semantic checking.
        callable: TypeSpecializedCallable,
        /// Ordered ordinary values and non-first-class region adapters.
        arguments: Vec<TypeSpecializedForeignCallArgument>,
        /// Checked authority for the foreign and potentially unsafe effect.
        authorization: LIRCallAuthorization,
    },
}

/// One exact field/value pair supplied to a memberwise constructor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedStructFieldInitializer {
    pub(crate) field: TypeSpecializedFieldID,
    pub(crate) value: TypeSpecializedValueID,
}

/// One exact payload slot/value pair supplied to an enum constructor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedEnumPayloadInitializer {
    pub(crate) slot: TypeSpecializedEnumPayloadSlotID,
    pub(crate) value: TypeSpecializedValueID,
}

/// One exact callable selected for a specialized call or evidence entry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedCallable {
    /// A Lace-defined function with a closed signature and executable body.
    Function(TypeSpecializedFunctionID),
    /// A bodyless foreign declaration with a checked ABI contract.
    ForeignFunction(TypeSpecializedForeignFunctionID),
    /// A bodyless authenticated compiler operation.
    CompilerOperation(TypeSpecializedCompilerOperationID),
    /// A compiler-known operation with no Lace definition.
    KernelIntrinsic(GenericLIRKernelIntrinsic),
}

/// One bodyless callable in the draft's global first-reachability ledger.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedExternalCallable {
    /// A bodyless foreign declaration.
    ForeignFunction(TypeSpecializedForeignFunctionID),
    /// A bodyless authenticated compiler operation.
    CompilerOperation(TypeSpecializedCompilerOperationID),
}

impl TypeSpecializedExternalCallable {
    /// Widens this external-only identity for a call or evidence table.
    pub(crate) const fn as_callable(self) -> TypeSpecializedCallable {
        match self {
            Self::ForeignFunction(id) => TypeSpecializedCallable::ForeignFunction(id),
            Self::CompilerOperation(id) => TypeSpecializedCallable::CompilerOperation(id),
        }
    }
}

/// The sole source-anchored control-flow operation ending a specialized block.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedTerminator {
    pub(crate) source_span: Option<Span>,
    pub(crate) kind: TypeSpecializedTerminatorKind,
}

/// A concrete control-flow transfer between specialized basic blocks.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedTerminatorKind {
    /// Transfers one value to the enclosing function's exit.
    Return(TypeSpecializedValueID),
    /// Transfers control and ordered operands to one exact block.
    Branch(TypeSpecializedBranchDestination),
    /// Selects one of two destinations from a canonical Bool value.
    ConditionalBranch {
        condition: TypeSpecializedValueID,
        true_destination: TypeSpecializedBranchDestination,
        false_destination: TypeSpecializedBranchDestination,
    },
    /// Selects one destination from a complete runtime-possible enum inventory.
    SwitchEnum {
        scrutinee: TypeSpecializedValueID,
        case_groups: Vec<TypeSpecializedEnumSwitchCaseGroup>,
    },
    /// Ends after one available value of a closed uninhabited type.
    Unreachable { source: TypeSpecializedValueID },
    /// Ends after an authenticated unconditional trap call.
    Trap,
}

/// One nonempty set of specialized enum cases selecting the same edge.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedEnumSwitchCaseGroup {
    pub(crate) cases: Vec<TypeSpecializedEnumCaseID>,
    pub(crate) destination: TypeSpecializedBranchDestination,
}

/// One specialized control-flow edge and its ordered incoming operands.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct TypeSpecializedBranchDestination {
    pub(crate) target: TypeSpecializedBlockID,
    pub(crate) incoming: Vec<TypeSpecializedIncomingOperand>,
}

/// The specialized origin of one destination block parameter.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeSpecializedIncomingOperand {
    /// One specialized SSA value available in the predecessor.
    Value(TypeSpecializedValueID),
    /// One rehomed payload slot produced by an exact enum-switch edge.
    Payload(TypeSpecializedEnumPayloadSlotID),
}

/// Complete plan-to-draft identity relation for bodyless callables and symbols.
///
/// All identities are predeclared before any external record, evidence table,
/// or function body is copied. A reference can therefore resolve a declaration
/// discovered later without making presentation order semantic.
struct TypeSpecializedExternalIdentityMap {
    foreign_functions: Vec<TypeSpecializedForeignFunctionID>,
    compiler_operations: Vec<TypeSpecializedCompilerOperationID>,
    foreign_symbol_contracts: Vec<TypeSpecializedForeignSymbolContractID>,
}

/// Program-wide identities needed while copying a specialized function body.
///
/// Keeping these immutable relations together makes the translation contract
/// explicit: local block/value identity comes from an `InstanceIdentityMap`,
/// while nominal and callable identity comes from this shared context.
struct TypeSpecializationMaterializationContext<'a> {
    enum_ids: &'a [TypeSpecializedEnumID],
    struct_ids: &'a [TypeSpecializedStructID],
    function_ids: &'a [TypeSpecializedFunctionID],
    plan: &'a MonomorphizationPlan,
    external_identities: &'a TypeSpecializedExternalIdentityMap,
}

impl TypeSpecializedExternalIdentityMap {
    fn predeclare(plan: &MonomorphizationPlan, owner: TypeSpecializationDraftID) -> Self {
        Self {
            foreign_functions: plan
                .foreign_functions()
                .iter()
                .enumerate()
                .map(|(index, _)| TypeSpecializedForeignFunctionID::new(owner, index))
                .collect(),
            compiler_operations: plan
                .compiler_operations()
                .iter()
                .enumerate()
                .map(|(index, _)| TypeSpecializedCompilerOperationID::new(owner, index))
                .collect(),
            foreign_symbol_contracts: plan
                .foreign_symbol_contracts()
                .iter()
                .enumerate()
                .map(|(index, _)| TypeSpecializedForeignSymbolContractID::new(owner, index))
                .collect(),
        }
    }

    fn foreign_function(
        &self,
        plan: &MonomorphizationPlan,
        source: PlannedForeignFunctionID,
    ) -> TypeSpecializedForeignFunctionID {
        let planned = plan
            .foreign_function(source)
            .expect("a specialized foreign identity belongs to its plan");
        self.foreign_functions[planned.id().index()]
    }

    fn compiler_operation(
        &self,
        plan: &MonomorphizationPlan,
        source: PlannedCompilerOperationID,
    ) -> TypeSpecializedCompilerOperationID {
        let planned = plan
            .compiler_operation(source)
            .expect("a specialized compiler-operation identity belongs to its plan");
        self.compiler_operations[planned.id().index()]
    }

    fn foreign_symbol_contract(
        &self,
        plan: &MonomorphizationPlan,
        source: PlannedForeignSymbolContractID,
    ) -> TypeSpecializedForeignSymbolContractID {
        let planned = plan
            .foreign_symbol_contract(source)
            .expect("a specialized foreign-symbol identity belongs to its plan");
        self.foreign_symbol_contracts[planned.id().index()]
    }

    fn callable(
        &self,
        plan: &MonomorphizationPlan,
        source: PlannedCallable,
        functions: &[TypeSpecializedFunctionID],
    ) -> TypeSpecializedCallable {
        match source {
            PlannedCallable::Function(function) => {
                let function = plan
                    .instance(function)
                    .expect("a specialized callable function belongs to its plan");
                TypeSpecializedCallable::Function(functions[function.id().index()])
            }
            PlannedCallable::ForeignFunction(foreign) => {
                TypeSpecializedCallable::ForeignFunction(self.foreign_function(plan, foreign))
            }
            PlannedCallable::CompilerOperation(operation) => {
                TypeSpecializedCallable::CompilerOperation(self.compiler_operation(plan, operation))
            }
            PlannedCallable::KernelIntrinsic(intrinsic) => {
                TypeSpecializedCallable::KernelIntrinsic(intrinsic)
            }
        }
    }

    /// Rehomes one external-only planner identity without widening its kind.
    fn external_callable(
        &self,
        plan: &MonomorphizationPlan,
        source: PlannedExternalCallable,
    ) -> TypeSpecializedExternalCallable {
        match source {
            PlannedExternalCallable::ForeignFunction(foreign) => {
                TypeSpecializedExternalCallable::ForeignFunction(
                    self.foreign_function(plan, foreign),
                )
            }
            PlannedExternalCallable::CompilerOperation(operation) => {
                TypeSpecializedExternalCallable::CompilerOperation(
                    self.compiler_operation(plan, operation),
                )
            }
        }
    }
}

/// Copies all planned nominal definitions and function templates under closed types.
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
    let external_identities = TypeSpecializedExternalIdentityMap::predeclare(plan, id);
    let foreign_functions =
        materialize_foreign_functions(source, plan, &function_ids, &external_identities);
    let compiler_operations =
        materialize_compiler_operations(source, plan, &function_ids, &external_identities);
    let foreign_symbol_contracts = materialize_foreign_symbol_contracts(plan, &external_identities);
    let external_callables = plan
        .external_callables()
        .iter()
        .map(|callable| external_identities.external_callable(plan, *callable))
        .collect();
    let enum_ids = plan
        .enum_instances()
        .iter()
        .enumerate()
        .map(|(index, _)| TypeSpecializedEnumID::new(id, index))
        .collect::<Vec<_>>();
    let enums = plan
        .enum_instances()
        .iter()
        .map(|instance| materialize_enum_definition(source, instance, &enum_ids))
        .collect();
    let struct_ids = plan
        .struct_instances()
        .iter()
        .enumerate()
        .map(|(index, _)| TypeSpecializedStructID::new(id, index))
        .collect::<Vec<_>>();
    let structs = plan
        .struct_instances()
        .iter()
        .map(|instance| materialize_struct_definition(source, instance, &struct_ids))
        .collect();
    let roots = plan
        .roots()
        .iter()
        .map(|root| function_ids[root.index()])
        .collect();
    let mut linkage_names = HashSet::new();
    let materialization = TypeSpecializationMaterializationContext {
        enum_ids: &enum_ids,
        struct_ids: &struct_ids,
        function_ids: &function_ids,
        plan,
        external_identities: &external_identities,
    };
    let functions = plan
        .instances()
        .iter()
        .map(|instance| {
            materialize_function_instance(source, instance, &materialization, &mut linkage_names)
        })
        .collect();
    let draft = TypeSpecializationDraft {
        id,
        target_description: plan.target_description(),
        source,
        plan,
        roots,
        foreign_functions,
        compiler_operations,
        foreign_symbol_contracts,
        external_callables,
        enums,
        structs,
        functions,
    };
    draft.assert_structural_invariants();
    draft.assert_external_call_contracts();
    draft.assert_kernel_call_contracts();
    draft
}

/// Fills one complete enum after all draft-owned enum IDs exist.
///
/// Source order controls presentation, while owner-qualified source IDs select
/// each planned case and payload slot. Keeping those roles separate prevents a
/// pruned application or an internal vector permutation from reinterpreting a
/// payload type under the wrong source position.
fn materialize_enum_definition(
    source: &GenericLIRProgram,
    instance: &crate::PlannedEnumInstance,
    enum_ids: &[TypeSpecializedEnumID],
) -> TypeSpecializedEnumDefinition {
    let id = enum_ids[instance.id().index()];
    let source_definition = source
        .enum_definition(instance.key().source())
        .expect("a planned enum instance retains its generic-LIR definition");
    assert_eq!(source_definition.cases().len(), instance.cases().len());
    let cases = source_definition
        .cases()
        .iter()
        .map(|case| {
            let closed = instance
                .cases()
                .iter()
                .find(|closed| closed.source() == case.id())
                .expect("a planned enum closes every exact source case identity");
            assert_eq!(closed.payload().len(), case.payload().len());
            let id = TypeSpecializedEnumCaseID::new(id, case.id().ordinal());
            let payload = case
                .payload()
                .iter()
                .map(|slot| {
                    let closed_slot = closed
                        .payload()
                        .iter()
                        .find(|closed_slot| closed_slot.source() == slot.id())
                        .expect("a planned enum case closes every exact source payload identity");
                    TypeSpecializedEnumPayloadSlot {
                        id: TypeSpecializedEnumPayloadSlotID::new(id, slot.id().ordinal()),
                        source: slot.id(),
                        external_label: slot.external_label().map(str::to_owned),
                        declaration_evidence_span: slot.declaration_evidence_span(),
                        type_expression_span: slot.type_expression_span(),
                        declared_type: TypeSpecializedType(closed_slot.type_()),
                    }
                })
                .collect();
            TypeSpecializedEnumCase {
                id,
                source: case.id(),
                name: case.name().to_owned(),
                source_span: case.source_span(),
                name_span: case.name_span(),
                payload,
            }
        })
        .collect();
    let runtime_possible_cases = instance
        .runtime_possible_cases()
        .iter()
        .map(|case| TypeSpecializedEnumCaseID::new(id, case.ordinal()))
        .collect();
    TypeSpecializedEnumDefinition {
        id,
        planned_instance: instance.id(),
        source: source_definition.id(),
        type_: TypeSpecializedType(instance.key().type_()),
        cases,
        runtime_possible_cases,
        requires_runtime_layout: instance.requires_runtime_layout(),
    }
}

/// Copies reachable foreign declarations under their plan-closed signatures.
fn materialize_foreign_functions(
    source: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
    functions: &[TypeSpecializedFunctionID],
    identities: &TypeSpecializedExternalIdentityMap,
) -> Vec<TypeSpecializedForeignFunction> {
    plan.foreign_functions()
        .iter()
        .map(|planned| {
            let declaration = source
                .foreign_function_declaration(planned.source())
                .expect("a planned foreign declaration belongs to its generic LIR program");
            assert_eq!(
                declaration.signature().parameters().len(),
                planned.parameter_types().len()
            );
            TypeSpecializedForeignFunction {
                id: identities.foreign_function(plan, planned.id()),
                planned: planned.id(),
                source: planned.source(),
                origin: materialize_external_origin(plan, planned.origin(), functions),
                display_name: declaration_name(source, declaration.declaration())
                    .unwrap_or("<anonymous>")
                    .to_owned(),
                declaration_span: declaration.declaration_span(),
                parameters: declaration
                    .signature()
                    .parameters()
                    .iter()
                    .zip(planned.parameter_types())
                    .map(
                        |(parameter, type_)| TypeSpecializedForeignCallableParameter {
                            external_label: parameter.external_label().map(str::to_owned),
                            type_: match type_ {
                                PlannedForeignParameterType::Value(type_) => {
                                    TypeSpecializedForeignParameterType::Value(TypeSpecializedType(
                                        *type_,
                                    ))
                                }
                                PlannedForeignParameterType::ByteRegion(kind) => {
                                    TypeSpecializedForeignParameterType::ByteRegion(*kind)
                                }
                            },
                        },
                    )
                    .collect(),
                effects: declaration.signature().effects(),
                return_type: TypeSpecializedType(planned.return_type()),
                linkage: TypeSpecializedForeignLinkage {
                    symbol_contract: identities
                        .foreign_symbol_contract(plan, planned.symbol_contract()),
                    clause_span: declaration.linkage().clause_span(),
                    calling_convention_span: declaration.linkage().calling_convention_span(),
                    symbol_span: declaration.linkage().symbol_span(),
                },
                abi_lowering_signature: declaration.abi_lowering_signature().clone(),
            }
        })
        .collect()
}

/// Copies reachable authenticated operations without interpreting their names.
fn materialize_compiler_operations(
    source: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
    functions: &[TypeSpecializedFunctionID],
    identities: &TypeSpecializedExternalIdentityMap,
) -> Vec<TypeSpecializedCompilerOperation> {
    plan.compiler_operations()
        .iter()
        .map(|planned| {
            let declaration = source
                .compiler_operation_declaration(planned.source())
                .expect("a planned compiler operation belongs to its generic LIR program");
            assert_eq!(
                declaration.parameters().len(),
                planned.parameter_types().len()
            );
            TypeSpecializedCompilerOperation {
                id: identities.compiler_operation(plan, planned.id()),
                planned: planned.id(),
                source: planned.source(),
                origin: materialize_external_origin(plan, planned.origin(), functions),
                kind: declaration.kind(),
                declaration_span: declaration.declaration_span(),
                parameters: declaration
                    .parameters()
                    .iter()
                    .zip(planned.parameter_types())
                    .map(|(parameter, type_)| TypeSpecializedCallableParameter {
                        external_label: parameter.external_label().map(str::to_owned),
                        type_: TypeSpecializedType(*type_),
                    })
                    .collect(),
                effects: declaration.effects(),
                return_type: TypeSpecializedType(planned.return_type()),
                scalar_outcome: planned.scalar_outcome(),
                scalar_range: planned.scalar_range(),
            }
        })
        .collect()
}

/// Copies each unique exact-symbol contract once in first-reachability order.
fn materialize_foreign_symbol_contracts(
    plan: &MonomorphizationPlan,
    identities: &TypeSpecializedExternalIdentityMap,
) -> Vec<TypeSpecializedForeignSymbolContract> {
    plan.foreign_symbol_contracts()
        .iter()
        .map(|planned| TypeSpecializedForeignSymbolContract {
            id: identities.foreign_symbol_contract(plan, planned.id()),
            planned: planned.id(),
            contract: planned.contract().clone(),
            first_declaration: identities.foreign_function(plan, planned.first_declaration()),
        })
        .collect()
}

/// Rehomes the first reachability edge while preserving its source evidence.
fn materialize_external_origin(
    plan: &MonomorphizationPlan,
    origin: PlannedExternalCallableOrigin,
    functions: &[TypeSpecializedFunctionID],
) -> TypeSpecializedExternalCallableOrigin {
    match origin {
        PlannedExternalCallableOrigin::Call {
            caller,
            instruction,
            source_span,
        } => {
            let caller = plan
                .instance(caller)
                .expect("a foreign-call origin belongs to its plan");
            TypeSpecializedExternalCallableOrigin::Call {
                caller: functions[caller.id().index()],
                instruction,
                source_span,
            }
        }
        PlannedExternalCallableOrigin::Evidence {
            consumer,
            witness,
            source_span,
        } => {
            let consumer = plan
                .instance(consumer)
                .expect("an external-evidence origin belongs to its plan");
            TypeSpecializedExternalCallableOrigin::Evidence {
                consumer: functions[consumer.id().index()],
                witness,
                source_span,
            }
        }
    }
}

/// Fills one definition after the complete draft-owned nominal ID set exists.
fn materialize_struct_definition(
    source: &GenericLIRProgram,
    instance: &crate::PlannedStructInstance,
    struct_ids: &[TypeSpecializedStructID],
) -> TypeSpecializedStructDefinition {
    let id = struct_ids[instance.id().index()];
    let source_definition = source
        .struct_definition(instance.key().source())
        .expect("a planned nominal instance retains its generic-LIR definition");
    assert_eq!(source_definition.fields().len(), instance.fields().len());
    let fields = source_definition
        .fields()
        .iter()
        .zip(instance.fields())
        .map(|(field, closed)| {
            assert_eq!(closed.source(), field.id());
            TypeSpecializedStoredField {
                id: TypeSpecializedFieldID::new(id, field.id().ordinal()),
                source: field.id(),
                name: field.name().to_owned(),
                declared_type: TypeSpecializedType(closed.type_()),
                mutability: field.mutability(),
            }
        })
        .collect();
    TypeSpecializedStructDefinition {
        id,
        planned_instance: instance.id(),
        source: source_definition.id(),
        type_: TypeSpecializedType(instance.key().type_()),
        fields,
        requires_runtime_layout: instance.requires_runtime_layout(),
    }
}

/// Materializes one planned function without deriving meaning from body order.
///
/// The plan and generic-LIR publication seals have already established type and
/// CFG validity. This operation first declares the complete surviving identity
/// relation, then copies the signature and body through exact lookups in it.
fn materialize_function_instance(
    source: &GenericLIRProgram,
    instance: &PlannedFunctionInstance,
    materialization: &TypeSpecializationMaterializationContext<'_>,
    linkage_names: &mut HashSet<String>,
) -> TypeSpecializedFunction {
    let function_id = materialization.function_ids[instance.id().index()];
    let function = source
        .function(instance.key().template())
        .expect("planned templates belong to the materialized generic LIR program");
    let closure = instance.closure();
    assert_eq!(closure.parameter_types.len(), function.parameters().len());

    let identities = InstanceIdentityMap::predeclare(function_id, function, closure);
    let planned_calls = get_planned_calls_by_instruction(instance, function, closure);
    let parameters = function
        .parameters()
        .iter()
        .zip(&closure.parameter_types)
        .map(|(parameter, type_)| TypeSpecializedParameter {
            value: identities.get_value(parameter.value()),
            source_declaration: parameter.declaration(),
            passing_mode: parameter.passing_mode(),
            type_: TypeSpecializedType(*type_),
        })
        .collect();
    let blocks = closure
        .blocks
        .iter()
        .map(|closed_block| {
            let block = function
                .find_block(closed_block.source_block)
                .expect("a planned reachable block belongs to its source function");
            materialize_block(
                block,
                closed_block,
                &identities,
                materialization,
                &planned_calls,
            )
        })
        .collect();

    let linkage_name = specialization_linkage_name(source, materialization.plan, instance.id());
    assert!(
        linkage_names.insert(linkage_name.clone()),
        "type-specialized function linkage names are globally unique"
    );
    TypeSpecializedFunction {
        id: function_id,
        planned_instance: instance.id(),
        template: function.id(),
        origin: instance.origin(),
        source_span: function.source_span(),
        linkage_name,
        effects: function.effects(),
        evidence: instance
            .evidence()
            .iter()
            .map(|evidence| TypeSpecializedConformance {
                witness: evidence.witness(),
                requirement_targets: evidence
                    .requirement_targets()
                    .iter()
                    .map(|target| {
                        materialization.external_identities.callable(
                            materialization.plan,
                            *target,
                            materialization.function_ids,
                        )
                    })
                    .collect(),
            })
            .collect(),
        parameters,
        logical_result_type: TypeSpecializedType(closure.logical_result_type),
        return_type: TypeSpecializedType(closure.return_type),
        entry_block_id: identities.get_block(function.entry_block_id()),
        blocks,
    }
}

/// Copies one basic block under the function's complete identity relation.
fn materialize_block(
    block: &GenericLIRBlock,
    closed_block: &PlannedBlockClosure,
    identities: &InstanceIdentityMap,
    materialization: &TypeSpecializationMaterializationContext<'_>,
    planned_calls: &HashMap<GenericLIRValueID, PlannedCallable>,
) -> TypeSpecializedBlock {
    assert_eq!(closed_block.source_block, block.id());
    assert_eq!(closed_block.parameters.len(), block.parameters().len());
    assert_eq!(closed_block.instructions.len(), block.instructions().len());

    let parameters = block
        .parameters()
        .iter()
        .zip(&closed_block.parameters)
        .map(|(parameter, closed)| {
            assert_eq!(closed.source_value, parameter.value());
            TypeSpecializedBlockParameter {
                value: identities.get_value(parameter.value()),
                type_: TypeSpecializedType(closed.type_),
                source_span: parameter.source_span(),
            }
        })
        .collect();
    let instructions = block
        .instructions()
        .iter()
        .zip(&closed_block.instructions)
        .map(|(instruction, closed)| {
            materialize_instruction(
                instruction,
                closed,
                identities,
                materialization,
                planned_calls,
            )
        })
        .collect();
    let terminator = TypeSpecializedTerminator {
        source_span: block.terminator().source_span(),
        kind: materialize_terminator(
            block.terminator().kind(),
            &closed_block.terminator,
            identities,
            materialization,
        ),
    };

    TypeSpecializedBlock {
        id: identities.get_block(block.id()),
        display_name: block.display_name().map(str::to_owned),
        source_span: block.source_span(),
        parameters,
        instructions,
        terminator,
    }
}

// Instruction translation resolves two facts that are intentionally planned or
// predeclared elsewhere: calls obtain their exact selected target from the call
// map, and every operand/result obtains its output identity from the function
// identity map. The instruction's presentation position decides neither fact.
//
fn materialize_instruction(
    instruction: &GenericLIRInstruction,
    closed: &PlannedInstructionClosure,
    identities: &InstanceIdentityMap,
    materialization: &TypeSpecializationMaterializationContext<'_>,
    planned_calls: &HashMap<GenericLIRValueID, PlannedCallable>,
) -> TypeSpecializedInstruction {
    assert_eq!(closed.source_result, instruction.result());
    let kind = match instruction.kind() {
        GenericLIRInstructionKind::UnitConstant => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            TypeSpecializedInstructionKind::UnitConstant
        }
        GenericLIRInstructionKind::BooleanConstant(value) => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            TypeSpecializedInstructionKind::BooleanConstant(*value)
        }
        GenericLIRInstructionKind::IntegerConstant(value) => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            TypeSpecializedInstructionKind::IntegerConstant(*value)
        }
        GenericLIRInstructionKind::StringLiteral(value) => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            TypeSpecializedInstructionKind::StringLiteral(value.clone())
        }
        GenericLIRInstructionKind::StringCodeUnitCount { operand } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            TypeSpecializedInstructionKind::StringCodeUnitCount {
                operand: identities.get_value(*operand),
            }
        }
        GenericLIRInstructionKind::StringCodeUnit {
            operand,
            index,
            bounds_evidence,
        } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            TypeSpecializedInstructionKind::StringCodeUnit {
                operand: identities.get_value(*operand),
                index: identities.get_value(*index),
                bounds_evidence: *bounds_evidence,
            }
        }
        GenericLIRInstructionKind::ConstructTuple { elements } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            TypeSpecializedInstructionKind::ConstructTuple {
                elements: elements
                    .iter()
                    .map(|element| identities.get_value(*element))
                    .collect(),
            }
        }
        GenericLIRInstructionKind::ConstructArray { elements } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            assert!(closed.array_count_type.is_none());
            TypeSpecializedInstructionKind::ConstructArray {
                elements: elements
                    .iter()
                    .map(|element| identities.get_value(*element))
                    .collect(),
            }
        }
        GenericLIRInstructionKind::RepeatArray { element, .. } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            assert!(closed.array_count_type.is_none());
            TypeSpecializedInstructionKind::RepeatArray {
                element: identities.get_value(*element),
                count: closed_array_count(materialization.plan, closed.result_type),
            }
        }
        GenericLIRInstructionKind::ArrayCount { evaluated_base, .. } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            TypeSpecializedInstructionKind::ArrayCount {
                array_type: TypeSpecializedType::new(
                    closed
                        .array_count_type
                        .expect("a planned Array count retains its closed structural type"),
                ),
                evaluated_base: evaluated_base.map(|base| identities.get_value(base)),
            }
        }
        GenericLIRInstructionKind::CheckArrayIndex { index, .. } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            assert!(closed.enum_case_construction.is_none());
            assert!(closed.array_count_type.is_none());
            assert!(closed.array_element_operation_type.is_none());
            let check = closed
                .array_index_check
                .expect("a planned Array index check retains its closed bounds evidence");
            let bounds_evidence = match check.bounds_evidence {
                PlannedArrayBoundsEvidence::KnownInBounds { index } => {
                    TypeSpecializedArrayBoundsEvidence::KnownInBounds { index }
                }
                PlannedArrayBoundsEvidence::RuntimeGuardRequired => {
                    TypeSpecializedArrayBoundsEvidence::RuntimeGuardRequired
                }
            };
            TypeSpecializedInstructionKind::CheckArrayIndex {
                array_type: TypeSpecializedType::new(check.array_type),
                index: identities.get_value(*index),
                bounds_evidence,
            }
        }
        GenericLIRInstructionKind::CheckForeignByteRegionBounds {
            source,
            start,
            count,
            ..
        } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            let check = closed
                .foreign_byte_region_check
                .expect("planned byte-region check retains closed bounds evidence");
            let bounds_evidence = match check.bounds_evidence {
                PlannedForeignByteRegionBoundsEvidence::KnownInBounds { start, count } => {
                    TypeSpecializedForeignByteRegionBoundsEvidence::KnownInBounds { start, count }
                }
                PlannedForeignByteRegionBoundsEvidence::RuntimeGuardRequired => {
                    TypeSpecializedForeignByteRegionBoundsEvidence::RuntimeGuardRequired
                }
            };
            TypeSpecializedInstructionKind::CheckForeignByteRegionBounds {
                source: specialize_foreign_byte_region_source(
                    *source,
                    TypeSpecializedType::new(check.source_type),
                    identities,
                ),
                start: identities.get_value(*start),
                count: identities.get_value(*count),
                bounds_evidence,
            }
        }
        GenericLIRInstructionKind::SelectArrayElement {
            base,
            checked_index,
            ..
        } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            assert!(closed.enum_case_construction.is_none());
            assert!(closed.array_count_type.is_none());
            assert!(closed.array_index_check.is_none());
            TypeSpecializedInstructionKind::SelectArrayElement {
                array_type: TypeSpecializedType::new(
                    closed
                        .array_element_operation_type
                        .expect("a planned Array selection retains its closed Array type"),
                ),
                base: identities.get_value(*base),
                checked_index: identities.get_value(*checked_index),
            }
        }
        GenericLIRInstructionKind::UpdateArrayElements { base, updates, .. } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            assert!(closed.enum_case_construction.is_none());
            assert!(closed.array_count_type.is_none());
            assert!(closed.array_index_check.is_none());
            TypeSpecializedInstructionKind::UpdateArrayElements {
                array_type: TypeSpecializedType::new(
                    closed
                        .array_element_operation_type
                        .expect("a planned Array update retains its closed Array type"),
                ),
                base: identities.get_value(*base),
                updates: updates
                    .iter()
                    .map(|update| TypeSpecializedArrayElementUpdate {
                        checked_index: identities.get_value(update.checked_index()),
                        value: identities.get_value(update.value()),
                    })
                    .collect(),
            }
        }
        GenericLIRInstructionKind::ProjectTupleElement { base, ordinal } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            TypeSpecializedInstructionKind::ProjectTupleElement {
                base: identities.get_value(*base),
                ordinal: *ordinal,
            }
        }
        GenericLIRInstructionKind::UpdateTupleElement {
            base,
            ordinal,
            value,
        } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            TypeSpecializedInstructionKind::UpdateTupleElement {
                base: identities.get_value(*base),
                ordinal: *ordinal,
                value: identities.get_value(*value),
            }
        }
        GenericLIRInstructionKind::ConstructStruct { initializers, .. } => {
            assert!(closed.materialization.is_none());
            let Some(PlannedAggregateOperation::Construct { structure, fields }) =
                &closed.aggregate
            else {
                panic!("planned construction retains its exact nominal closure")
            };
            assert_eq!(fields.len(), initializers.len());
            let structure = materialization.struct_ids[structure.index()];
            TypeSpecializedInstructionKind::ConstructStruct {
                constructor: TypeSpecializedStructConstructorID::new(structure),
                initializers: initializers
                    .iter()
                    .zip(fields)
                    .map(|(initializer, planned_field)| {
                        assert_eq!(initializer.field(), *planned_field);
                        TypeSpecializedStructFieldInitializer {
                            field: TypeSpecializedFieldID::new(structure, planned_field.ordinal()),
                            value: identities.get_value(initializer.value()),
                        }
                    })
                    .collect(),
            }
        }
        GenericLIRInstructionKind::ConstructEnumCase { case, initializers } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            let planned = closed
                .enum_case_construction
                .as_ref()
                .expect("planned enum construction retains exact case closure");
            assert_eq!(planned.case, *case);
            assert_eq!(planned.slots.len(), initializers.len());
            let enumeration = materialization.enum_ids[planned.enumeration.index()];
            let case = TypeSpecializedEnumCaseID::new(enumeration, case.ordinal());
            TypeSpecializedInstructionKind::ConstructEnumCase {
                case,
                initializers: initializers
                    .iter()
                    .zip(&planned.slots)
                    .map(|(initializer, planned_slot)| {
                        assert_eq!(initializer.slot(), *planned_slot);
                        TypeSpecializedEnumPayloadInitializer {
                            slot: TypeSpecializedEnumPayloadSlotID::new(
                                case,
                                planned_slot.ordinal(),
                            ),
                            value: identities.get_value(initializer.value()),
                        }
                    })
                    .collect(),
            }
        }
        GenericLIRInstructionKind::ProjectField { base, field } => {
            assert!(closed.materialization.is_none());
            let Some(PlannedAggregateOperation::Project {
                structure,
                field: planned_field,
            }) = closed.aggregate
            else {
                panic!("planned projection retains its exact nominal closure")
            };
            assert_eq!(*field, planned_field);
            TypeSpecializedInstructionKind::ProjectField {
                base: identities.get_value(*base),
                field: TypeSpecializedFieldID::new(
                    materialization.struct_ids[structure.index()],
                    planned_field.ordinal(),
                ),
            }
        }
        GenericLIRInstructionKind::UpdateField { base, field, value } => {
            assert!(closed.materialization.is_none());
            let Some(PlannedAggregateOperation::Update {
                structure,
                field: planned_field,
            }) = closed.aggregate
            else {
                panic!("planned update retains its exact nominal closure")
            };
            assert_eq!(*field, planned_field);
            TypeSpecializedInstructionKind::UpdateField {
                base: identities.get_value(*base),
                field: TypeSpecializedFieldID::new(
                    materialization.struct_ids[structure.index()],
                    planned_field.ordinal(),
                ),
                value: identities.get_value(*value),
            }
        }
        GenericLIRInstructionKind::MaterializeCompileTimeTerm { .. } => {
            assert!(closed.aggregate.is_none());
            let Some(materialization) = closed.materialization else {
                panic!("readiness proves every materialization representable")
            };
            let value = match materialization {
                PlannedRuntimeMaterialization::Int { value, .. } => value,
                PlannedRuntimeMaterialization::Int32 { value, .. } => i128::from(value),
            };
            TypeSpecializedInstructionKind::IntegerConstant(value)
        }
        GenericLIRInstructionKind::Call {
            callable,
            arguments,
            authorization,
        } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            let planned = *planned_calls
                .get(&instruction.result())
                .expect("every source call has one exact planned edge");
            match (callable, planned) {
                (GenericLIRCallableReference::Function(_), PlannedCallable::Function(_))
                | (
                    GenericLIRCallableReference::KernelIntrinsic(_),
                    PlannedCallable::KernelIntrinsic(_),
                ) => {}
                (
                    GenericLIRCallableReference::ForeignFunction(source),
                    PlannedCallable::ForeignFunction(target),
                ) => assert_eq!(
                    *source,
                    materialization
                        .plan
                        .foreign_function(target)
                        .expect("a planned foreign call belongs to its plan")
                        .source(),
                    "a planned foreign call retains its generic-LIR declaration",
                ),
                (
                    GenericLIRCallableReference::CompilerOperation(source),
                    PlannedCallable::CompilerOperation(target),
                ) => assert_eq!(
                    *source,
                    materialization
                        .plan
                        .compiler_operation(target)
                        .expect("a planned compiler-operation call belongs to its plan")
                        .source(),
                    "a planned compiler-operation call retains its generic-LIR declaration",
                ),
                _ => panic!("planned callable kind matches its source instruction"),
            }
            let callable = materialization.external_identities.callable(
                materialization.plan,
                planned,
                materialization.function_ids,
            );
            TypeSpecializedInstructionKind::Call {
                callable,
                arguments: arguments
                    .iter()
                    .map(|argument| identities.get_value(*argument))
                    .collect(),
                authorization: *authorization,
            }
        }
        GenericLIRInstructionKind::ForeignCall {
            callable,
            arguments,
            authorization,
        } => {
            assert!(closed.materialization.is_none());
            assert!(closed.aggregate.is_none());
            let planned = *planned_calls
                .get(&instruction.result())
                .expect("every source foreign call has one exact planned edge");
            let (
                GenericLIRCallableReference::ForeignFunction(source),
                PlannedCallable::ForeignFunction(target),
            ) = (callable, planned)
            else {
                panic!("region-bearing ForeignCall targets one planned foreign declaration")
            };
            assert_eq!(
                *source,
                materialization
                    .plan
                    .foreign_function(target)
                    .expect("a planned region-bearing call belongs to its plan")
                    .source(),
            );
            let callable = materialization.external_identities.callable(
                materialization.plan,
                planned,
                materialization.function_ids,
            );
            let mut region_types = closed.foreign_byte_region_source_types.iter();
            let arguments =
                arguments
                    .iter()
                    .map(|argument| match argument {
                        crate::GenericLIRForeignCallArgument::Value(value) => {
                            TypeSpecializedForeignCallArgument::Value(identities.get_value(*value))
                        }
                        crate::GenericLIRForeignCallArgument::ByteRegion(region) => {
                            TypeSpecializedForeignCallArgument::ByteRegion(
                                TypeSpecializedForeignByteRegionArgument {
                                    source: specialize_foreign_byte_region_source(
                                        region.source(),
                                        TypeSpecializedType(*region_types.next().expect(
                                            "each region operand has one closed source type",
                                        )),
                                        identities,
                                    ),
                                    start: identities.get_value(region.start()),
                                    count: identities.get_value(region.count()),
                                    bounds_check: identities.get_value(region.bounds_check()),
                                },
                            )
                        }
                    })
                    .collect();
            assert!(
                region_types.next().is_none(),
                "closed region source types correspond one-for-one with operands",
            );
            TypeSpecializedInstructionKind::ForeignCall {
                callable,
                arguments,
                authorization: *authorization,
            }
        }
    };
    TypeSpecializedInstruction {
        result: identities.get_value(instruction.result()),
        result_type: TypeSpecializedType(closed.result_type),
        source_span: instruction.source_span(),
        kind,
    }
}

/// Projects the nonnegative host cardinality from one closed Array type.
fn closed_array_count(
    plan: &MonomorphizationPlan,
    array_type: CanonicalSpecializationTermID,
) -> usize {
    let CanonicalSpecializationTermKind::ArrayType { count, .. } = plan
        .term(array_type)
        .expect("a repeated Array result type belongs to its plan")
        .kind()
    else {
        panic!("a repeated Array result has a structural Array type")
    };
    let CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::SignedInteger {
        value,
        ..
    }) = plan
        .term(*count)
        .expect("a closed repeated Array count belongs to its plan")
        .kind()
    else {
        panic!("a reachable repeated Array has a concrete count")
    };
    usize::try_from(*value).expect("a planned Array count is nonnegative and host-representable")
}

// Ordinary terminators contain no type-level work after planning. Enum switches
// additionally consume the planner's exact closed nominal instance so case
// ordinals are rehomed under the right specialized owner.
fn materialize_terminator(
    source: &GenericLIRTerminatorKind,
    planned: &PlannedTerminatorClosure,
    identities: &InstanceIdentityMap,
    materialization: &TypeSpecializationMaterializationContext<'_>,
) -> TypeSpecializedTerminatorKind {
    match (source, planned) {
        (GenericLIRTerminatorKind::Return(value), PlannedTerminatorClosure::Return) => {
            TypeSpecializedTerminatorKind::Return(identities.get_value(*value))
        }
        (GenericLIRTerminatorKind::Branch(destination), PlannedTerminatorClosure::Branch) => {
            TypeSpecializedTerminatorKind::Branch(materialize_branch_destination(
                destination,
                identities,
            ))
        }
        (
            GenericLIRTerminatorKind::ConditionalBranch {
                condition,
                true_destination,
                false_destination,
            },
            PlannedTerminatorClosure::ConditionalBranch,
        ) => TypeSpecializedTerminatorKind::ConditionalBranch {
            condition: identities.get_value(*condition),
            true_destination: materialize_branch_destination(true_destination, identities),
            false_destination: materialize_branch_destination(false_destination, identities),
        },
        (
            GenericLIRTerminatorKind::SwitchEnum {
                scrutinee,
                case_groups,
            },
            PlannedTerminatorClosure::SwitchEnum(planned),
        ) => {
            assert_eq!(planned.source_scrutinee, *scrutinee);
            let enumeration = materialization.enum_ids[planned.enumeration.index()];
            let source_enumeration = planned
                .case_groups
                .iter()
                .find_map(|group| group.cases.first())
                .expect("a planned enum switch retains one nonempty case group")
                .enumeration();
            assert_eq!(
                materialization
                    .plan
                    .enum_instance(planned.enumeration)
                    .expect("a planned switch enum belongs to its plan")
                    .key()
                    .source(),
                source_enumeration,
            );
            let case_groups = planned
                .case_groups
                .iter()
                .map(|planned_group| {
                    let group = case_groups
                        .iter()
                        .find(|group| group.destination().target() == planned_group.source_target)
                        .expect("a planned switch group retains its stable source destination");
                    assert!(planned_group
                        .cases
                        .iter()
                        .all(|case| group.cases().contains(case)));
                    let group_enumeration = planned_group
                        .cases
                        .first()
                        .expect("a planned enum switch group remains nonempty")
                        .enumeration();
                    assert_eq!(group_enumeration, source_enumeration);
                    TypeSpecializedEnumSwitchCaseGroup {
                        cases: planned_group
                            .cases
                            .iter()
                            .map(|case| {
                                assert_eq!(case.enumeration(), group_enumeration);
                                TypeSpecializedEnumCaseID::new(enumeration, case.ordinal())
                            })
                            .collect(),
                        destination: materialize_enum_switch_destination(
                            group.destination(),
                            planned_group,
                            enumeration,
                            identities,
                        ),
                    }
                })
                .collect();
            TypeSpecializedTerminatorKind::SwitchEnum {
                scrutinee: identities.get_value(*scrutinee),
                case_groups,
            }
        }
        (
            GenericLIRTerminatorKind::Unreachable { source },
            PlannedTerminatorClosure::Unreachable {
                source: planned_source,
            },
        ) => TypeSpecializedTerminatorKind::Unreachable {
            source: {
                assert_eq!(source, planned_source);
                identities.get_value(*source)
            },
        },
        (
            GenericLIRTerminatorKind::SwitchEnum { scrutinee, .. },
            PlannedTerminatorClosure::Unreachable { source },
        ) => {
            assert_eq!(scrutinee, source);
            TypeSpecializedTerminatorKind::Unreachable {
                source: identities.get_value(*source),
            }
        }
        (GenericLIRTerminatorKind::Trap, PlannedTerminatorClosure::Trap) => {
            TypeSpecializedTerminatorKind::Trap
        }
        _ => panic!("a planned terminator closure matches its generic-LIR source kind"),
    }
}

// An ordinary destination maps every predecessor-owned SSA argument through
// the complete identity relation. This covers forward edges and backedges;
// payload-producing switch edges use the distinct helper below.
//
fn materialize_branch_destination(
    source: &GenericLIRBranchDestination,
    identities: &InstanceIdentityMap,
) -> TypeSpecializedBranchDestination {
    TypeSpecializedBranchDestination {
        target: identities.get_block(source.target()),
        incoming: source
            .incoming()
            .iter()
            .map(|incoming| {
                let GenericLIRIncomingOperand::Value(value) = incoming else {
                    panic!("an ordinary planned edge cannot produce an enum payload")
                };
                TypeSpecializedIncomingOperand::Value(identities.get_value(*value))
            })
            .collect(),
    }
}

/// Rehomes both predecessor values and exact edge-produced enum payloads.
///
/// The planned group is intentionally consumed here: its retained source
/// provenance must agree with generic LIR before a payload ordinal is placed
/// under the already-selected specialized enum instance.
fn materialize_enum_switch_destination(
    source: &GenericLIRBranchDestination,
    planned: &PlannedEnumSwitchCaseGroup,
    enumeration: TypeSpecializedEnumID,
    identities: &InstanceIdentityMap,
) -> TypeSpecializedBranchDestination {
    assert_eq!(source.incoming().len(), planned.incoming.len());
    let incoming = source
        .incoming()
        .iter()
        .zip(&planned.incoming)
        .map(|(source, planned)| match (source, planned) {
            (GenericLIRIncomingOperand::Value(source), PlannedIncomingOperand::Value(planned)) => {
                assert_eq!(source, planned);
                TypeSpecializedIncomingOperand::Value(identities.get_value(*source))
            }
            (
                GenericLIRIncomingOperand::Payload(source),
                PlannedIncomingOperand::Payload(planned),
            ) => {
                assert_eq!(source, planned);
                let case = TypeSpecializedEnumCaseID::new(enumeration, source.case().ordinal());
                TypeSpecializedIncomingOperand::Payload(TypeSpecializedEnumPayloadSlotID::new(
                    case,
                    source.ordinal(),
                ))
            }
            _ => panic!("a planned switch operand retains its exact source provenance"),
        })
        .collect();
    TypeSpecializedBranchDestination {
        target: identities.get_block(source.target()),
        incoming,
    }
}

/// Indexes planned calls by the source instruction identity they resolve.
///
/// A traversal cursor would make block presentation part of the plan/draft
/// contract. Exact instruction lookup instead permits blocks to be reordered
/// without changing which call target each instruction receives.
fn get_planned_calls_by_instruction(
    instance: &PlannedFunctionInstance,
    function: &GenericLIRFunction,
    closure: &PlannedFunctionClosure,
) -> HashMap<GenericLIRValueID, PlannedCallable> {
    let mut calls = HashMap::with_capacity(instance.calls().len());
    for call in instance.calls() {
        assert!(
            calls.insert(call.instruction(), call.target()).is_none(),
            "one source call instruction has exactly one planned target"
        );
    }
    let source_call_count = closure
        .blocks
        .iter()
        .map(|closed| {
            function
                .find_block(closed.source_block)
                .expect("a planned reachable block belongs to its source function")
        })
        .flat_map(GenericLIRBlock::instructions)
        .filter(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::Call { .. }
                    | GenericLIRInstructionKind::ForeignCall { .. }
            )
        })
        .count();
    assert_eq!(
        calls.len(),
        source_call_count,
        "the planned call map covers every source call exactly once"
    );
    calls
}

/// The surviving source-to-specialized identity relation for one function.
///
/// Values share one source index space across function parameters, block
/// parameters, and instruction results. Blocks retain their separate stable
/// index space. Predeclaring the complete surviving subset before body
/// translation makes every retained operand and edge a total exact lookup,
/// including forward edges and backedges, while omitted blocks cannot leak
/// through an accidentally reconstructed identity.
struct InstanceIdentityMap {
    output_function: TypeSpecializedFunctionID,
    source_function: GenericLIRFunctionID,
    blocks: HashMap<GenericLIRBlockID, TypeSpecializedBlockID>,
    values: HashMap<GenericLIRValueID, TypeSpecializedValueID>,
}

impl InstanceIdentityMap {
    /// Inventories every surviving source block and SSA definition.
    fn predeclare(
        output_function: TypeSpecializedFunctionID,
        source_function: &GenericLIRFunction,
        closure: &PlannedFunctionClosure,
    ) -> Self {
        let mut identities = Self {
            output_function,
            source_function: source_function.id(),
            blocks: HashMap::new(),
            values: HashMap::new(),
        };
        for parameter in source_function.parameters() {
            identities.predeclare_value(parameter.value());
        }
        for closed_block in &closure.blocks {
            let block = source_function
                .find_block(closed_block.source_block)
                .expect("a planned reachable block belongs to its source function");
            identities.predeclare_block(block.id());
            for parameter in block.parameters() {
                identities.predeclare_value(parameter.value());
            }
            for instruction in block.instructions() {
                identities.predeclare_value(instruction.result());
            }
        }
        identities
    }

    /// Declares the specialized block with the source block's stable index.
    fn predeclare_block(&mut self, source: GenericLIRBlockID) {
        assert_eq!(
            source.function(),
            self.source_function,
            "materialized blocks originate in the copied template"
        );
        let output = TypeSpecializedBlockID::new(self.output_function, source.index());
        assert!(
            self.blocks.insert(source, output).is_none(),
            "a materialized basic block is declared once"
        );
    }

    /// Declares the specialized value with the source value's stable index.
    fn predeclare_value(&mut self, source: GenericLIRValueID) {
        assert_eq!(
            source.function(),
            self.source_function,
            "materialized values originate in the copied template"
        );
        let output = TypeSpecializedValueID::new(self.output_function, source.index());
        assert!(
            self.values.insert(source, output).is_none(),
            "a materialized SSA value is declared once"
        );
    }

    /// Resolves one exact source block through the complete inventory.
    fn get_block(&self, source: GenericLIRBlockID) -> TypeSpecializedBlockID {
        *self
            .blocks
            .get(&source)
            .expect("a source block was predeclared before control-flow translation")
    }

    /// Resolves one exact source value through the complete inventory.
    fn get_value(&self, source: GenericLIRValueID) -> TypeSpecializedValueID {
        *self
            .values
            .get(&source)
            .expect("a source value was predeclared before body translation")
    }
}

/// The closed logical contract of a bodyless callable in a specialization draft.
struct TypeSpecializedExternalSignature<'a> {
    parameters: &'a [TypeSpecializedCallableParameter],
    effects: LIRCallableEffects,
    result_type: TypeSpecializedType,
}

/// The operands and result supplied by one specialized external call site.
struct TypeSpecializedExternalCall<'a> {
    arguments: &'a [TypeSpecializedValueID],
    authorization: LIRCallAuthorization,
    result_type: TypeSpecializedType,
}

impl TypeSpecializationDraft<'_> {
    /// Confirms that one plan edge was rehomed without changing its target.
    ///
    /// This relation is intentionally identity-based. Equal signatures do not
    /// make two foreign declarations interchangeable, and authenticated target
    /// operations do not become foreign declarations merely because both are
    /// bodyless at this boundary.
    fn assert_callable_matches_planned(
        &self,
        actual: TypeSpecializedCallable,
        planned: PlannedCallable,
    ) {
        match (actual, planned) {
            (TypeSpecializedCallable::Function(actual), PlannedCallable::Function(expected)) => {
                let actual = self
                    .function(actual)
                    .expect("type-specialized evidence targets belong to the same draft");
                assert_eq!(
                    actual.planned_instance, expected,
                    "type-specialized evidence retains its exact planned callable target"
                );
            }
            (
                TypeSpecializedCallable::ForeignFunction(actual),
                PlannedCallable::ForeignFunction(expected),
            ) => {
                let actual = self
                    .foreign_function(actual)
                    .expect("type-specialized evidence targets belong to the same draft");
                assert_eq!(
                    actual.planned, expected,
                    "type-specialized evidence retains its exact planned callable target"
                );
            }
            (
                TypeSpecializedCallable::CompilerOperation(actual),
                PlannedCallable::CompilerOperation(expected),
            ) => {
                let actual = self
                    .compiler_operation(actual)
                    .expect("type-specialized evidence targets belong to the same draft");
                assert_eq!(
                    actual.planned, expected,
                    "type-specialized evidence retains its exact planned callable target"
                );
            }
            (
                TypeSpecializedCallable::KernelIntrinsic(actual),
                PlannedCallable::KernelIntrinsic(expected),
            ) => assert_eq!(
                actual, expected,
                "type-specialized evidence retains its exact planned callable target"
            ),
            _ => panic!("type-specialized evidence retains its planned callable kind"),
        }
    }

    /// Re-proves every external call and evidence edge in the closed draft.
    ///
    /// Generic LIR and planning have already checked these relations, but this
    /// phase minted new callable and value identities. Rechecking at that
    /// ownership boundary prevents monomorphic sealing from consulting generic
    /// declarations to recover identity, kind, authorization, or logical types.
    pub(crate) fn assert_external_call_contracts(&self) {
        for function in &self.functions {
            let source_function = self
                .source
                .function(function.template)
                .expect("a type-specialized function retains its source template");
            let instance = self
                .plan
                .instance(function.planned_instance)
                .expect("a type-specialized function retains its planned instance");
            let closure = instance.closure();
            let planned_calls =
                get_planned_calls_by_instruction(instance, source_function, closure);
            let identities = InstanceIdentityMap::predeclare(function.id, source_function, closure);

            let mut value_types = HashMap::new();
            for parameter in &function.parameters {
                assert!(value_types
                    .insert(parameter.value, parameter.type_)
                    .is_none());
            }
            for block in &function.blocks {
                for parameter in &block.parameters {
                    assert!(value_types
                        .insert(parameter.value, parameter.type_)
                        .is_none());
                }
                for instruction in &block.instructions {
                    assert!(value_types
                        .insert(instruction.result, instruction.result_type)
                        .is_none());
                }
            }

            for block in &function.blocks {
                let closed_block = closure
                    .blocks
                    .iter()
                    .find(|closed| identities.get_block(closed.source_block) == block.id)
                    .expect("a specialized reachable block retains planned source identity");
                let source_block = source_function
                    .find_block(closed_block.source_block)
                    .expect("a specialized reachable block retains its source identity");
                for (instruction, source_instruction) in
                    block.instructions.iter().zip(source_block.instructions())
                {
                    let TypeSpecializedInstructionKind::Call {
                        callable,
                        arguments,
                        authorization,
                    } = &instruction.kind
                    else {
                        continue;
                    };
                    let GenericLIRInstructionKind::Call {
                        callable: source_callable,
                        arguments: source_arguments,
                        authorization: source_authorization,
                    } = source_instruction.kind()
                    else {
                        panic!("a type-specialized call retains its source operation")
                    };
                    assert_eq!(
                        authorization, source_authorization,
                        "a type-specialized external call retains its source authorization"
                    );
                    assert_eq!(arguments.len(), source_arguments.len());
                    for (argument, source_argument) in arguments.iter().zip(source_arguments) {
                        assert_eq!(*argument, identities.get_value(*source_argument));
                    }

                    let planned = *planned_calls
                        .get(&source_instruction.result())
                        .expect("a type-specialized call retains one exact planned edge");
                    match source_callable {
                        GenericLIRCallableReference::ForeignFunction(source) => {
                            let TypeSpecializedCallable::ForeignFunction(target) = callable else {
                                panic!(
                                    "a type-specialized external call retains its generic-LIR callable kind"
                                )
                            };
                            let PlannedCallable::ForeignFunction(planned_target) = planned else {
                                panic!(
                                    "a type-specialized external call retains its generic-LIR callable kind"
                                )
                            };
                            let target = self
                                .foreign_function(*target)
                                .expect("a type-specialized external call targets its own draft");
                            assert_eq!(
                                target.source, *source,
                                "a type-specialized external call retains its planned source declaration"
                            );
                            assert_eq!(
                                target.planned, planned_target,
                                "a type-specialized external call retains its planned source declaration"
                            );
                            let value_parameters = target
                                .parameters
                                .iter()
                                .map(|parameter| TypeSpecializedCallableParameter {
                                    external_label: parameter.external_label.clone(),
                                    type_: match parameter.type_ {
                                        TypeSpecializedForeignParameterType::Value(type_) => type_,
                                        TypeSpecializedForeignParameterType::ByteRegion(_) => panic!(
                                            "ordinary Call cannot target a region-bearing foreign signature"
                                        ),
                                    },
                                })
                                .collect::<Vec<_>>();
                            self.assert_external_signature(
                                TypeSpecializedExternalSignature {
                                    parameters: &value_parameters,
                                    effects: target.effects,
                                    result_type: target.return_type,
                                },
                                TypeSpecializedExternalCall {
                                    arguments,
                                    authorization: *authorization,
                                    result_type: instruction.result_type,
                                },
                                &value_types,
                            );
                        }
                        GenericLIRCallableReference::CompilerOperation(source) => {
                            let TypeSpecializedCallable::CompilerOperation(target) = callable
                            else {
                                panic!(
                                    "a type-specialized external call retains its generic-LIR callable kind"
                                )
                            };
                            let PlannedCallable::CompilerOperation(planned_target) = planned else {
                                panic!(
                                    "a type-specialized external call retains its generic-LIR callable kind"
                                )
                            };
                            let target = self
                                .compiler_operation(*target)
                                .expect("a type-specialized external call targets its own draft");
                            assert_eq!(
                                target.source, *source,
                                "a type-specialized external call retains its planned source declaration"
                            );
                            assert_eq!(
                                target.planned, planned_target,
                                "a type-specialized external call retains its planned source declaration"
                            );
                            self.assert_external_signature(
                                TypeSpecializedExternalSignature {
                                    parameters: &target.parameters,
                                    effects: target.effects,
                                    result_type: target.return_type,
                                },
                                TypeSpecializedExternalCall {
                                    arguments,
                                    authorization: *authorization,
                                    result_type: instruction.result_type,
                                },
                                &value_types,
                            );
                        }
                        GenericLIRCallableReference::Function(_)
                        | GenericLIRCallableReference::KernelIntrinsic(_) => {}
                    }
                }
            }

            for (evidence, planned_evidence) in function.evidence.iter().zip(instance.evidence()) {
                assert_eq!(evidence.witness, planned_evidence.witness());
                assert_eq!(
                    evidence.requirement_targets.len(),
                    planned_evidence.requirement_targets().len()
                );
                for (actual, planned) in evidence
                    .requirement_targets
                    .iter()
                    .zip(planned_evidence.requirement_targets())
                {
                    self.assert_callable_matches_planned(*actual, *planned);
                }
            }
        }
    }

    /// Checks the closed logical signature of one bodyless call.
    fn assert_external_signature(
        &self,
        signature: TypeSpecializedExternalSignature<'_>,
        call: TypeSpecializedExternalCall<'_>,
        value_types: &HashMap<TypeSpecializedValueID, TypeSpecializedType>,
    ) {
        assert_eq!(
            call.authorization.is_explicit(),
            signature.effects.requires_unsafe_authorization(),
            "a type-specialized external-call authorization matches its callable effects"
        );
        assert_eq!(
            call.arguments.len(),
            signature.parameters.len(),
            "a type-specialized external call supplies every logical parameter, including Unit"
        );
        for (argument, parameter) in call.arguments.iter().zip(signature.parameters) {
            assert_eq!(
                value_types
                    .get(argument)
                    .copied()
                    .expect("a type-specialized external operand names a function-local value"),
                parameter.type_,
                "a type-specialized external-call operand has its logical parameter type"
            );
        }
        assert_eq!(
            call.result_type, signature.result_type,
            "a type-specialized external-call result has its logical result type"
        );
    }

    fn assert_structural_invariants(&self) {
        assert_eq!(
            self.target_description,
            self.source.target_description(),
            "a type-specialization draft retains its generic program's selected target"
        );
        assert_eq!(
            self.target_description,
            self.plan.target_description(),
            "a type-specialization draft retains its plan's selected target"
        );
        assert_eq!(self.plan.instances().len(), self.functions.len());
        assert_eq!(self.plan.enum_instances().len(), self.enums.len());
        assert_eq!(self.plan.struct_instances().len(), self.structs.len());
        assert_eq!(
            self.plan.foreign_functions().len(),
            self.foreign_functions.len()
        );
        assert_eq!(
            self.plan.compiler_operations().len(),
            self.compiler_operations.len()
        );
        assert_eq!(
            self.plan.foreign_symbol_contracts().len(),
            self.foreign_symbol_contracts.len()
        );
        for (index, foreign) in self.foreign_functions.iter().enumerate() {
            assert_eq!(
                foreign.id,
                TypeSpecializedForeignFunctionID::new(self.id, index)
            );
            let planned = self
                .plan
                .foreign_function(foreign.planned)
                .expect("a draft foreign declaration retains its planned identity");
            assert_eq!(foreign.source, planned.source());
            assert_eq!(
                foreign
                    .parameters
                    .iter()
                    .map(|parameter| match parameter.type_ {
                        TypeSpecializedForeignParameterType::Value(type_) => {
                            PlannedForeignParameterType::Value(type_.term())
                        }
                        TypeSpecializedForeignParameterType::ByteRegion(kind) => {
                            PlannedForeignParameterType::ByteRegion(kind)
                        }
                    })
                    .collect::<Vec<_>>(),
                planned.parameter_types()
            );
            assert_eq!(foreign.return_type.term(), planned.return_type());
            self.foreign_symbol_contract(foreign.linkage.symbol_contract)
                .expect("a draft foreign linkage resolves its canonical symbol contract");
        }
        for (index, operation) in self.compiler_operations.iter().enumerate() {
            assert_eq!(
                operation.id,
                TypeSpecializedCompilerOperationID::new(self.id, index)
            );
            let planned = self
                .plan
                .compiler_operation(operation.planned)
                .expect("a draft compiler operation retains its planned identity");
            assert_eq!(operation.source, planned.source());
            assert_eq!(
                operation
                    .parameters
                    .iter()
                    .map(|parameter| parameter.type_.term())
                    .collect::<Vec<_>>(),
                planned.parameter_types()
            );
            assert_eq!(operation.return_type.term(), planned.return_type());
            assert_eq!(
                operation.scalar_outcome,
                planned.scalar_outcome(),
                "a type-specialized compiler operation preserves exact planned scalar outcome evidence",
            );
            assert_eq!(
                operation.scalar_range,
                planned.scalar_range(),
                "a type-specialized compiler operation preserves exact planned scalar range evidence",
            );
        }
        for (index, contract) in self.foreign_symbol_contracts.iter().enumerate() {
            assert_eq!(
                contract.id,
                TypeSpecializedForeignSymbolContractID::new(self.id, index)
            );
            let planned = self
                .plan
                .foreign_symbol_contract(contract.planned)
                .expect("a draft symbol contract retains its planned identity");
            assert_eq!(&contract.contract, planned.contract());
            assert_eq!(
                self.foreign_function(contract.first_declaration)
                    .map(|foreign| foreign.planned),
                Some(planned.first_declaration())
            );
        }
        assert_eq!(
            self.external_callables.len(),
            self.plan.external_callables().len()
        );
        for (actual, planned) in self
            .external_callables
            .iter()
            .zip(self.plan.external_callables())
        {
            self.assert_callable_matches_planned(actual.as_callable(), planned.as_callable());
        }

        for (index, enumeration) in self.enums.iter().enumerate() {
            assert_eq!(enumeration.id, TypeSpecializedEnumID::new(self.id, index));
            assert_eq!(enumeration.planned_instance.index(), index);
            let planned = self
                .plan
                .enum_instance(enumeration.planned_instance)
                .expect("a draft enum retains its planned instance");
            let source = self
                .source
                .enum_definition(enumeration.source)
                .expect("a draft enum retains its generic-LIR source");
            assert_eq!(planned.key().source(), source.id());
            assert_eq!(enumeration.type_.term(), planned.key().type_());
            assert_eq!(
                enumeration.requires_runtime_layout,
                planned.requires_runtime_layout(),
            );
            assert_eq!(
                self.enum_definition_for_type(enumeration.type_)
                    .map(|definition| definition.id),
                Some(enumeration.id),
            );
            assert_eq!(enumeration.cases.len(), source.cases().len());
            assert_eq!(enumeration.cases.len(), planned.cases().len());
            for ((case, source_case), closed_case) in enumeration
                .cases
                .iter()
                .zip(source.cases())
                .zip(planned.cases())
            {
                assert_eq!(case.id.enumeration(), enumeration.id);
                assert_eq!(case.id.ordinal(), source_case.id().ordinal());
                assert_eq!(case.source, source_case.id());
                assert_eq!(case.source, closed_case.source());
                assert_eq!(case.name, source_case.name());
                assert_eq!(case.source_span, source_case.source_span());
                assert_eq!(case.name_span, source_case.name_span());
                assert_eq!(self.enum_case(case.id).map(|case| case.id), Some(case.id));
                assert_eq!(case.payload.len(), source_case.payload().len());
                assert_eq!(case.payload.len(), closed_case.payload().len());
                for ((slot, source_slot), closed_slot) in case
                    .payload
                    .iter()
                    .zip(source_case.payload())
                    .zip(closed_case.payload())
                {
                    assert_eq!(slot.id.case(), case.id);
                    assert_eq!(slot.id.ordinal(), source_slot.id().ordinal());
                    assert_eq!(slot.source, source_slot.id());
                    assert_eq!(slot.source, closed_slot.source());
                    assert_eq!(slot.external_label.as_deref(), source_slot.external_label());
                    assert_eq!(
                        slot.declaration_evidence_span,
                        source_slot.declaration_evidence_span()
                    );
                    assert_eq!(
                        slot.type_expression_span,
                        source_slot.type_expression_span()
                    );
                    assert_eq!(slot.declared_type.term(), closed_slot.type_());
                    assert_eq!(
                        self.enum_payload_slot(slot.id).map(|stored| stored.id),
                        Some(slot.id),
                    );
                }
            }
            assert_eq!(
                enumeration.runtime_possible_cases,
                planned
                    .runtime_possible_cases()
                    .iter()
                    .map(|case| TypeSpecializedEnumCaseID::new(enumeration.id, case.ordinal()))
                    .collect::<Vec<_>>(),
            );
        }

        // Nominal definitions are complete before any function body can name
        // them. Every field preserves both its source owner/ordinal and its
        // type closed under this exact planned nominal instance.
        for (index, structure) in self.structs.iter().enumerate() {
            assert_eq!(structure.id, TypeSpecializedStructID::new(self.id, index));
            assert_eq!(structure.planned_instance.index(), index);
            let planned = self
                .plan
                .struct_instance(structure.planned_instance)
                .expect("a draft nominal definition retains its planned instance");
            let source = self
                .source
                .struct_definition(structure.source)
                .expect("a draft nominal definition retains its generic-LIR source");
            assert_eq!(planned.key().source(), source.id());
            assert_eq!(structure.type_.term(), planned.key().type_());
            assert_eq!(
                structure.requires_runtime_layout,
                planned.requires_runtime_layout(),
            );
            assert_eq!(
                self.struct_definition_for_type(structure.type_)
                    .map(|definition| definition.id),
                Some(structure.id)
            );
            assert_eq!(structure.fields.len(), source.fields().len());
            assert_eq!(structure.fields.len(), planned.fields().len());
            for ((field, source_field), closed_field) in structure
                .fields
                .iter()
                .zip(source.fields())
                .zip(planned.fields())
            {
                assert_eq!(field.id.structure(), structure.id);
                assert_eq!(field.id.ordinal(), source_field.id().ordinal());
                assert_eq!(field.source, source_field.id());
                assert_eq!(field.source, closed_field.source());
                assert_eq!(field.name, source_field.name());
                assert_eq!(field.declared_type.term(), closed_field.type_());
                assert_eq!(field.mutability, source_field.mutability());
                assert_eq!(
                    self.stored_field(field.id).map(|field| field.id),
                    Some(field.id)
                );
                self.plan
                    .term(field.declared_type.term())
                    .expect("a closed nominal field type belongs to the plan");
            }
        }

        // Each function must remain aligned with both sources of truth that
        // materialization consumes: its planned closed facts and its exact
        // generic template. Reconstructing the expected identity relation lets
        // this seal audit IDs without relying on the implementation's maps.
        //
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
            let closure = planned.closure();
            let identities = InstanceIdentityMap::predeclare(function.id, source_function, closure);
            assert_eq!(function.origin, planned.origin());
            assert_eq!(function.source_span, source_function.source_span());
            assert_eq!(function.evidence.len(), planned.evidence().len());
            for (evidence, planned_evidence) in function.evidence.iter().zip(planned.evidence()) {
                assert_eq!(evidence.witness, planned_evidence.witness());
                self.plan
                    .witness(evidence.witness)
                    .expect("draft evidence belongs to the specialization plan");
                assert_eq!(
                    evidence.requirement_targets.len(),
                    planned_evidence.requirement_targets().len()
                );
                for (actual, target) in evidence
                    .requirement_targets
                    .iter()
                    .zip(planned_evidence.requirement_targets())
                {
                    self.assert_callable_matches_planned(*actual, *target);
                }
            }
            self.plan
                .term(function.logical_result_type.term())
                .expect("a draft logical result type belongs to its specialization plan");
            self.plan
                .term(function.return_type.term())
                .expect("a draft internal outcome type belongs to its specialization plan");
            assert_eq!(
                function.logical_result_type.term(),
                closure.logical_result_type
            );
            assert_eq!(function.return_type.term(), closure.return_type);
            assert_eq!(
                function.parameters.len(),
                source_function.parameters().len()
            );
            for ((parameter, source_parameter), closed_type) in function
                .parameters
                .iter()
                .zip(source_function.parameters())
                .zip(&closure.parameter_types)
            {
                assert_eq!(
                    parameter.value,
                    identities.get_value(source_parameter.value())
                );
                assert_eq!(parameter.value.function(), function.id);
                assert_eq!(parameter.source_declaration, source_parameter.declaration());
                assert_eq!(parameter.passing_mode, source_parameter.passing_mode());
                assert_eq!(parameter.type_.term(), *closed_type);
                self.plan
                    .term(parameter.type_.term())
                    .expect("a draft parameter type belongs to its specialization plan");
            }
            assert_eq!(
                function.entry_block_id,
                identities.get_block(source_function.entry_block_id())
            );
            assert_eq!(function.entry_block_id.function(), function.id);
            function
                .find_block(function.entry_block_id)
                .expect("a draft function resolves its exact entry block");

            // Surviving blocks preserve source presentation only for
            // deterministic observation. Every semantic reference is checked
            // against stable source IDs, including parameters, instruction
            // results, and terminator edges.
            //
            assert_eq!(function.blocks.len(), closure.blocks.len());
            for (block, closed_block) in function.blocks.iter().zip(&closure.blocks) {
                let source_block = source_function
                    .find_block(closed_block.source_block)
                    .expect("a specialized reachable block belongs to its source function");
                assert_eq!(closed_block.source_block, source_block.id());
                assert_eq!(block.id, identities.get_block(source_block.id()));
                assert_eq!(block.id.function(), function.id);
                assert_eq!(block.display_name.as_deref(), source_block.display_name());
                assert_eq!(block.source_span, source_block.source_span());
                assert_eq!(block.parameters.len(), source_block.parameters().len());
                assert_eq!(block.parameters.len(), closed_block.parameters.len());
                for ((parameter, source_parameter), closed_parameter) in block
                    .parameters
                    .iter()
                    .zip(source_block.parameters())
                    .zip(&closed_block.parameters)
                {
                    assert_eq!(closed_parameter.source_value, source_parameter.value());
                    assert_eq!(
                        parameter.value,
                        identities.get_value(source_parameter.value())
                    );
                    assert_eq!(parameter.type_.term(), closed_parameter.type_);
                    assert_eq!(parameter.source_span, source_parameter.source_span());
                    self.plan
                        .term(parameter.type_.term())
                        .expect("a draft block-parameter type belongs to its plan");
                }
                assert_eq!(block.instructions.len(), source_block.instructions().len());
                for ((instruction, source_instruction), closed_instruction) in block
                    .instructions
                    .iter()
                    .zip(source_block.instructions())
                    .zip(&closed_block.instructions)
                {
                    assert_eq!(
                        closed_instruction.source_result,
                        source_instruction.result()
                    );
                    assert_eq!(
                        instruction.result,
                        identities.get_value(source_instruction.result())
                    );
                    assert_eq!(
                        instruction.result_type.term(),
                        closed_instruction.result_type
                    );
                    assert_eq!(instruction.source_span, source_instruction.source_span());
                    self.plan
                        .term(instruction.result_type.term())
                        .expect("a draft result type belongs to its specialization plan");
                    match &instruction.kind {
                        TypeSpecializedInstructionKind::StringLiteral(value) => {
                            let GenericLIRInstructionKind::StringLiteral(source_value) =
                                source_instruction.kind()
                            else {
                                panic!("a specialized String literal retains its source operation")
                            };
                            assert_eq!(value, source_value);
                        }
                        TypeSpecializedInstructionKind::StringCodeUnitCount { operand } => {
                            let GenericLIRInstructionKind::StringCodeUnitCount {
                                operand: source_operand,
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized String count retains its source operation")
                            };
                            assert_eq!(*operand, identities.get_value(*source_operand));
                        }
                        TypeSpecializedInstructionKind::StringCodeUnit {
                            operand,
                            index,
                            bounds_evidence,
                        } => {
                            let GenericLIRInstructionKind::StringCodeUnit {
                                operand: source_operand,
                                index: source_index,
                                bounds_evidence: source_evidence,
                            } = source_instruction.kind()
                            else {
                                panic!(
                                    "a specialized String observation retains its source operation"
                                )
                            };
                            assert_eq!(*operand, identities.get_value(*source_operand));
                            assert_eq!(*index, identities.get_value(*source_index));
                            assert_eq!(bounds_evidence, source_evidence);
                        }
                        TypeSpecializedInstructionKind::ConstructTuple { elements } => {
                            let GenericLIRInstructionKind::ConstructTuple {
                                elements: source_elements,
                            } = source_instruction.kind()
                            else {
                                panic!(
                                    "a specialized tuple construction retains its source operation"
                                )
                            };
                            assert!(closed_instruction.aggregate.is_none());
                            assert_eq!(elements.len(), source_elements.len());
                            assert!(elements.iter().zip(source_elements).all(
                                |(element, source)| { *element == identities.get_value(*source) }
                            ));
                            let Some(CanonicalSpecializationTermKind::TupleType {
                                elements: element_types,
                            }) = self
                                .plan
                                .term(instruction.result_type.term())
                                .map(|term| term.kind())
                            else {
                                panic!(
                                    "a specialized tuple construction has a structural tuple type"
                                )
                            };
                            assert_eq!(elements.len(), element_types.len());
                        }
                        TypeSpecializedInstructionKind::ConstructArray { elements } => {
                            let GenericLIRInstructionKind::ConstructArray {
                                elements: source_elements,
                            } = source_instruction.kind()
                            else {
                                panic!(
                                    "a specialized Array construction retains its source operation"
                                )
                            };
                            assert!(closed_instruction.aggregate.is_none());
                            assert_eq!(elements.len(), source_elements.len());
                            assert!(
                                elements
                                    .iter()
                                    .zip(source_elements)
                                    .all(|(element, source)| *element
                                        == identities.get_value(*source))
                            );
                            let Some(CanonicalSpecializationTermKind::ArrayType { count, .. }) =
                                self.plan
                                    .term(instruction.result_type.term())
                                    .map(|term| term.kind())
                            else {
                                panic!(
                                    "a specialized Array construction has a structural Array type"
                                )
                            };
                            let count = self
                                .plan
                                .term(*count)
                                .expect("a specialized Array count belongs to its plan");
                            let CanonicalSpecializationTermKind::Concrete(
                                CanonicalSpecializationValue::SignedInteger { value, .. },
                            ) = count.kind()
                            else {
                                panic!("a reachable Array construction has a concrete count")
                            };
                            assert_eq!(usize::try_from(*value).ok(), Some(elements.len()));
                        }
                        TypeSpecializedInstructionKind::RepeatArray { element, count } => {
                            let GenericLIRInstructionKind::RepeatArray {
                                element: source_element,
                                ..
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized repeated Array retains its source operation")
                            };
                            assert_eq!(*element, identities.get_value(*source_element));
                            assert_eq!(
                                *count,
                                closed_array_count(self.plan, instruction.result_type.term()),
                            );
                        }
                        TypeSpecializedInstructionKind::ArrayCount {
                            array_type,
                            evaluated_base,
                        } => {
                            let GenericLIRInstructionKind::ArrayCount {
                                evaluated_base: source_base,
                                ..
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized Array count retains its source operation")
                            };
                            assert_eq!(
                                evaluated_base.map(TypeSpecializedValueID::index),
                                source_base
                                    .map(|base| identities.get_value(base))
                                    .map(TypeSpecializedValueID::index),
                            );
                            assert_eq!(
                                Some(array_type.term()),
                                closed_instruction.array_count_type,
                            );
                            assert!(matches!(
                                self.plan
                                    .term(array_type.term())
                                    .expect("an Array count type belongs to its plan")
                                    .kind(),
                                CanonicalSpecializationTermKind::ArrayType { .. }
                            ));
                        }
                        TypeSpecializedInstructionKind::CheckArrayIndex {
                            array_type,
                            index,
                            bounds_evidence,
                        } => {
                            let GenericLIRInstructionKind::CheckArrayIndex {
                                index: source_index,
                                ..
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized Array check retains its source operation")
                            };
                            let check = closed_instruction
                                .array_index_check
                                .expect("a specialized Array check has one planned closure");
                            assert_eq!(array_type.term(), check.array_type);
                            assert_eq!(*index, identities.get_value(*source_index));
                            assert_eq!(
                                *bounds_evidence,
                                match check.bounds_evidence {
                                    PlannedArrayBoundsEvidence::KnownInBounds { index } =>
                                        TypeSpecializedArrayBoundsEvidence::KnownInBounds { index },
                                    PlannedArrayBoundsEvidence::RuntimeGuardRequired =>
                                        TypeSpecializedArrayBoundsEvidence::RuntimeGuardRequired,
                                },
                            );
                            let CanonicalSpecializationTermKind::ArrayType { count, element } =
                                self.plan
                                    .term(array_type.term())
                                    .expect("a specialized Array check type belongs to its plan")
                                    .kind()
                            else {
                                panic!("a specialized Array check has structural Array type")
                            };
                            let _ = element;
                            assert!(matches!(
                                self.plan
                                    .term(instruction.result_type.term())
                                    .expect("a specialized Array check result belongs to its plan")
                                    .kind(),
                                CanonicalSpecializationTermKind::Concrete(
                                    CanonicalSpecializationValue::BuiltinType(
                                        crate::GenericLIRBuiltinType::Int
                                    )
                                )
                            ));
                            let CanonicalSpecializationTermKind::Concrete(
                                CanonicalSpecializationValue::SignedInteger {
                                    value: count, ..
                                },
                            ) = self
                                .plan
                                .term(*count)
                                .expect("a specialized Array count belongs to its plan")
                                .kind()
                            else {
                                panic!("a specialized Array check has concrete count")
                            };
                            assert!(*count > 0);
                            if let TypeSpecializedArrayBoundsEvidence::KnownInBounds { index } =
                                bounds_evidence
                            {
                                assert!((0..*count).contains(index));
                            }
                        }
                        TypeSpecializedInstructionKind::CheckForeignByteRegionBounds {
                            source,
                            start,
                            count,
                            bounds_evidence,
                        } => {
                            let GenericLIRInstructionKind::CheckForeignByteRegionBounds {
                                source: source_value,
                                start: source_start,
                                count: source_count,
                                ..
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized region check retains its source operation")
                            };
                            let check = closed_instruction
                                .foreign_byte_region_check
                                .expect("a specialized region check has planned evidence");
                            assert_eq!(source.source_type().term(), check.source_type);
                            assert_eq!(
                                *source,
                                specialize_foreign_byte_region_source(
                                    *source_value,
                                    TypeSpecializedType::new(check.source_type),
                                    &identities,
                                )
                            );
                            assert_eq!(*start, identities.get_value(*source_start));
                            assert_eq!(*count, identities.get_value(*source_count));
                            assert_eq!(
                                *bounds_evidence,
                                match check.bounds_evidence {
                                    PlannedForeignByteRegionBoundsEvidence::KnownInBounds {
                                        start,
                                        count,
                                    } => TypeSpecializedForeignByteRegionBoundsEvidence::KnownInBounds {
                                        start,
                                        count,
                                    },
                                    PlannedForeignByteRegionBoundsEvidence::RuntimeGuardRequired => {
                                        TypeSpecializedForeignByteRegionBoundsEvidence::RuntimeGuardRequired
                                    }
                                },
                            );
                        }
                        TypeSpecializedInstructionKind::SelectArrayElement {
                            array_type,
                            base,
                            checked_index,
                        } => {
                            let GenericLIRInstructionKind::SelectArrayElement {
                                base: source_base,
                                checked_index: source_checked_index,
                                ..
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized Array selection retains its source operation")
                            };
                            assert_eq!(
                                Some(array_type.term()),
                                closed_instruction.array_element_operation_type,
                            );
                            assert_eq!(*base, identities.get_value(*source_base));
                            assert_eq!(*checked_index, identities.get_value(*source_checked_index),);
                            let CanonicalSpecializationTermKind::ArrayType { element, .. } = self
                                .plan
                                .term(array_type.term())
                                .expect("a specialized Array selection type belongs to its plan")
                                .kind()
                            else {
                                panic!("a specialized Array selection has structural Array type")
                            };
                            assert_eq!(*element, instruction.result_type.term());
                        }
                        TypeSpecializedInstructionKind::UpdateArrayElements {
                            array_type,
                            base,
                            updates,
                        } => {
                            let GenericLIRInstructionKind::UpdateArrayElements {
                                base: source_base,
                                updates: source_updates,
                                ..
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized Array update retains its source operation")
                            };
                            assert_eq!(
                                Some(array_type.term()),
                                closed_instruction.array_element_operation_type,
                            );
                            assert_eq!(instruction.result_type, *array_type);
                            assert_eq!(*base, identities.get_value(*source_base));
                            assert_eq!(updates.len(), source_updates.len());
                            assert!(updates.iter().zip(source_updates).all(|(update, source)| {
                                update.checked_index == identities.get_value(source.checked_index())
                                    && update.value == identities.get_value(source.value())
                            }));
                        }
                        TypeSpecializedInstructionKind::ProjectTupleElement { base, ordinal } => {
                            let GenericLIRInstructionKind::ProjectTupleElement {
                                base: source_base,
                                ordinal: source_ordinal,
                            } = source_instruction.kind()
                            else {
                                panic!(
                                    "a specialized tuple projection retains its source operation"
                                )
                            };
                            assert!(closed_instruction.aggregate.is_none());
                            assert_eq!(*base, identities.get_value(*source_base));
                            assert_eq!(*ordinal, *source_ordinal);
                        }
                        TypeSpecializedInstructionKind::UpdateTupleElement {
                            base,
                            ordinal,
                            value,
                        } => {
                            let GenericLIRInstructionKind::UpdateTupleElement {
                                base: source_base,
                                ordinal: source_ordinal,
                                value: source_value,
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized tuple update retains its source operation")
                            };
                            assert!(closed_instruction.aggregate.is_none());
                            assert_eq!(*base, identities.get_value(*source_base));
                            assert_eq!(*ordinal, *source_ordinal);
                            assert_eq!(*value, identities.get_value(*source_value));
                        }
                        TypeSpecializedInstructionKind::ConstructStruct {
                            constructor,
                            initializers,
                        } => {
                            let GenericLIRInstructionKind::ConstructStruct {
                                initializers: source_initializers,
                                ..
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized construction retains its source operation")
                            };
                            let Some(PlannedAggregateOperation::Construct { structure, fields }) =
                                &closed_instruction.aggregate
                            else {
                                panic!("a specialized construction retains its planned closure")
                            };
                            let planned_structure = self
                                .structs
                                .get(structure.index())
                                .expect("a construction's planned structure was materialized");
                            assert_eq!(constructor.structure(), planned_structure.id);
                            assert_eq!(instruction.result_type, planned_structure.type_);
                            assert_eq!(initializers.len(), source_initializers.len());
                            assert_eq!(initializers.len(), fields.len());
                            for ((initializer, source_initializer), source_field) in
                                initializers.iter().zip(source_initializers).zip(fields)
                            {
                                assert_eq!(source_initializer.field(), *source_field);
                                assert_eq!(initializer.field.structure(), planned_structure.id);
                                assert_eq!(initializer.field.ordinal(), source_field.ordinal());
                                assert_eq!(
                                    initializer.value,
                                    identities.get_value(source_initializer.value())
                                );
                            }
                        }
                        TypeSpecializedInstructionKind::ConstructEnumCase {
                            case,
                            initializers,
                        } => {
                            let GenericLIRInstructionKind::ConstructEnumCase {
                                case: source_case,
                                initializers: source_initializers,
                            } = source_instruction.kind()
                            else {
                                panic!(
                                    "a specialized enum construction retains its source operation"
                                )
                            };
                            let planned = closed_instruction
                                .enum_case_construction
                                .as_ref()
                                .expect("a specialized enum construction retains planned evidence");
                            assert_eq!(planned.case, *source_case);
                            let enumeration = &self.enums[planned.enumeration.index()];
                            assert_eq!(case.enumeration(), enumeration.id);
                            assert_eq!(case.ordinal(), source_case.ordinal());
                            assert_eq!(
                                self.enum_case(*case).map(|case| case.source),
                                Some(*source_case),
                            );
                            assert_eq!(instruction.result_type, enumeration.type_);
                            assert_eq!(initializers.len(), source_initializers.len());
                            assert_eq!(initializers.len(), planned.slots.len());
                            for ((initializer, source_initializer), planned_slot) in initializers
                                .iter()
                                .zip(source_initializers)
                                .zip(&planned.slots)
                            {
                                assert_eq!(source_initializer.slot(), *planned_slot);
                                assert_eq!(initializer.slot.case(), *case);
                                assert_eq!(initializer.slot.ordinal(), planned_slot.ordinal());
                                assert_eq!(
                                    initializer.value,
                                    identities.get_value(source_initializer.value())
                                );
                                assert_eq!(
                                    self.enum_payload_slot(initializer.slot)
                                        .map(|slot| slot.source),
                                    Some(*planned_slot),
                                );
                            }
                        }
                        TypeSpecializedInstructionKind::ProjectField { base, field } => {
                            let GenericLIRInstructionKind::ProjectField {
                                base: source_base,
                                field: source_field,
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized projection retains its source operation")
                            };
                            let Some(PlannedAggregateOperation::Project {
                                structure,
                                field: planned_field,
                            }) = closed_instruction.aggregate
                            else {
                                panic!("a specialized projection retains its planned closure")
                            };
                            assert_eq!(*base, identities.get_value(*source_base));
                            assert_eq!(*source_field, planned_field);
                            assert_eq!(field.structure(), self.structs[structure.index()].id);
                            assert_eq!(field.ordinal(), planned_field.ordinal());
                            let stored = self
                                .stored_field(*field)
                                .expect("a specialized projection field resolves exactly");
                            assert_eq!(stored.source, planned_field);
                            assert_eq!(instruction.result_type, stored.declared_type);
                        }
                        TypeSpecializedInstructionKind::UpdateField { base, field, value } => {
                            let GenericLIRInstructionKind::UpdateField {
                                base: source_base,
                                field: source_field,
                                value: source_value,
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized update retains its source operation")
                            };
                            let Some(PlannedAggregateOperation::Update {
                                structure,
                                field: planned_field,
                            }) = closed_instruction.aggregate
                            else {
                                panic!("a specialized update retains its planned closure")
                            };
                            assert_eq!(*base, identities.get_value(*source_base));
                            assert_eq!(*value, identities.get_value(*source_value));
                            assert_eq!(*source_field, planned_field);
                            assert_eq!(field.structure(), self.structs[structure.index()].id);
                            assert_eq!(field.ordinal(), planned_field.ordinal());
                            let stored = self
                                .stored_field(*field)
                                .expect("a specialized update field resolves exactly");
                            assert_eq!(stored.source, planned_field);
                            assert_eq!(
                                instruction.result_type,
                                self.structs[structure.index()].type_
                            );
                        }
                        TypeSpecializedInstructionKind::Call {
                            callable: TypeSpecializedCallable::Function(target),
                            arguments,
                            ..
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
                        TypeSpecializedInstructionKind::ForeignCall { arguments, .. } => {
                            let GenericLIRInstructionKind::ForeignCall {
                                arguments: source_arguments,
                                ..
                            } = source_instruction.kind()
                            else {
                                panic!("a specialized ForeignCall retains its source operation")
                            };
                            assert_eq!(arguments.len(), source_arguments.len());
                            for (argument, source) in arguments.iter().zip(source_arguments) {
                                match (argument, source) {
                                    (
                                        TypeSpecializedForeignCallArgument::Value(value),
                                        crate::GenericLIRForeignCallArgument::Value(source),
                                    ) => assert_eq!(*value, identities.get_value(*source)),
                                    (
                                        TypeSpecializedForeignCallArgument::ByteRegion(region),
                                        crate::GenericLIRForeignCallArgument::ByteRegion(source),
                                    ) => {
                                        assert_eq!(
                                            region.source,
                                            specialize_foreign_byte_region_source(
                                                source.source(),
                                                region.source.source_type(),
                                                &identities,
                                            )
                                        );
                                        assert_eq!(
                                            region.start,
                                            identities.get_value(source.start())
                                        );
                                        assert_eq!(
                                            region.count,
                                            identities.get_value(source.count())
                                        );
                                        assert_eq!(
                                            region.bounds_check,
                                            identities.get_value(source.bounds_check()),
                                        );
                                    }
                                    _ => panic!(
                                        "specialized ForeignCall preserves operand categories"
                                    ),
                                }
                            }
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
                self.assert_terminator_alignment(
                    &block.terminator.kind,
                    source_block.terminator().kind(),
                    &closed_block.terminator,
                    &identities,
                );
            }
        }
        for root in &self.roots {
            self.function(*root)
                .expect("a draft root belongs to the same draft");
        }
    }

    /// Audits the exact source/plan/draft relation for one control-flow exit.
    ///
    /// Enum cases cross two ownership boundaries here. The planner retains
    /// source case identity and selects one closed nominal instance; the draft
    /// must preserve each group while rehoming every case under that instance.
    fn assert_terminator_alignment(
        &self,
        actual: &TypeSpecializedTerminatorKind,
        source: &GenericLIRTerminatorKind,
        planned: &PlannedTerminatorClosure,
        identities: &InstanceIdentityMap,
    ) {
        match (actual, source, planned) {
            (
                TypeSpecializedTerminatorKind::Return(actual),
                GenericLIRTerminatorKind::Return(source),
                PlannedTerminatorClosure::Return,
            ) => assert_eq!(*actual, identities.get_value(*source)),
            (
                TypeSpecializedTerminatorKind::Branch(actual),
                GenericLIRTerminatorKind::Branch(source),
                PlannedTerminatorClosure::Branch,
            ) => assert_specialized_destination_alignment(actual, source, identities),
            (
                TypeSpecializedTerminatorKind::ConditionalBranch {
                    condition: actual_condition,
                    true_destination: actual_true,
                    false_destination: actual_false,
                },
                GenericLIRTerminatorKind::ConditionalBranch {
                    condition: source_condition,
                    true_destination: source_true,
                    false_destination: source_false,
                },
                PlannedTerminatorClosure::ConditionalBranch,
            ) => {
                assert_eq!(*actual_condition, identities.get_value(*source_condition));
                assert_specialized_destination_alignment(actual_true, source_true, identities);
                assert_specialized_destination_alignment(actual_false, source_false, identities);
            }
            (
                TypeSpecializedTerminatorKind::SwitchEnum {
                    scrutinee: actual_scrutinee,
                    case_groups: actual_groups,
                },
                GenericLIRTerminatorKind::SwitchEnum {
                    scrutinee: source_scrutinee,
                    case_groups: source_groups,
                },
                PlannedTerminatorClosure::SwitchEnum(planned),
            ) => {
                assert_eq!(planned.source_scrutinee, *source_scrutinee);
                assert_eq!(*actual_scrutinee, identities.get_value(*source_scrutinee));
                let enumeration = &self.enums[planned.enumeration.index()];
                let source_enumeration = planned
                    .case_groups
                    .iter()
                    .find_map(|group| group.cases.first())
                    .expect("a planned enum switch retains one nonempty case group")
                    .enumeration();
                assert_eq!(enumeration.source, source_enumeration);
                assert_eq!(actual_groups.len(), planned.case_groups.len());
                for (actual_group, planned_group) in actual_groups.iter().zip(&planned.case_groups)
                {
                    let source_group = source_groups
                        .iter()
                        .find(|group| group.destination().target() == planned_group.source_target)
                        .expect("a specialized group retains its stable source destination");
                    assert!(planned_group
                        .cases
                        .iter()
                        .all(|case| source_group.cases().contains(case)));
                    assert_eq!(actual_group.cases.len(), planned_group.cases.len());
                    for (actual_case, source_case) in
                        actual_group.cases.iter().zip(&planned_group.cases)
                    {
                        assert_eq!(actual_case.enumeration(), enumeration.id);
                        assert_eq!(actual_case.ordinal(), source_case.ordinal());
                        assert_eq!(
                            self.enum_case(*actual_case).map(|case| case.source),
                            Some(*source_case),
                        );
                    }
                    assert_specialized_switch_destination_alignment(
                        &actual_group.destination,
                        source_group.destination(),
                        planned_group,
                        enumeration.id,
                        identities,
                    );
                }
            }
            (
                TypeSpecializedTerminatorKind::Unreachable {
                    source: actual_source,
                },
                GenericLIRTerminatorKind::Unreachable {
                    source: source_value,
                },
                PlannedTerminatorClosure::Unreachable {
                    source: planned_source,
                },
            ) => {
                assert_eq!(source_value, planned_source);
                assert_eq!(*actual_source, identities.get_value(*source_value));
            }
            (
                TypeSpecializedTerminatorKind::Unreachable {
                    source: actual_source,
                },
                GenericLIRTerminatorKind::SwitchEnum {
                    scrutinee: source_value,
                    ..
                },
                PlannedTerminatorClosure::Unreachable {
                    source: planned_source,
                },
            ) => {
                assert_eq!(source_value, planned_source);
                assert_eq!(*actual_source, identities.get_value(*source_value));
            }
            (
                TypeSpecializedTerminatorKind::Trap,
                GenericLIRTerminatorKind::Trap,
                PlannedTerminatorClosure::Trap,
            ) => {}
            _ => panic!("a type-specialized terminator retains its planned source kind"),
        }
    }
}

/// Checks one specialized edge against the exact generic function-local map.
fn assert_specialized_destination_alignment(
    actual: &TypeSpecializedBranchDestination,
    source: &GenericLIRBranchDestination,
    identities: &InstanceIdentityMap,
) {
    assert_eq!(actual.target, identities.get_block(source.target()));
    assert_eq!(
        actual.incoming,
        source
            .incoming()
            .iter()
            .map(|incoming| {
                let GenericLIRIncomingOperand::Value(value) = incoming else {
                    panic!("an ordinary specialized edge retains only SSA values")
                };
                TypeSpecializedIncomingOperand::Value(identities.get_value(*value))
            })
            .collect::<Vec<_>>(),
    );
}

/// Checks a switch destination's preserved value-or-payload provenance.
fn assert_specialized_switch_destination_alignment(
    actual: &TypeSpecializedBranchDestination,
    source: &GenericLIRBranchDestination,
    planned: &PlannedEnumSwitchCaseGroup,
    enumeration: TypeSpecializedEnumID,
    identities: &InstanceIdentityMap,
) {
    assert_eq!(actual.target, identities.get_block(source.target()));
    assert_eq!(source.incoming().len(), planned.incoming.len());
    let expected = source
        .incoming()
        .iter()
        .zip(&planned.incoming)
        .map(|(source, planned)| match (source, planned) {
            (GenericLIRIncomingOperand::Value(source), PlannedIncomingOperand::Value(planned)) => {
                assert_eq!(source, planned);
                TypeSpecializedIncomingOperand::Value(identities.get_value(*source))
            }
            (
                GenericLIRIncomingOperand::Payload(source),
                PlannedIncomingOperand::Payload(planned),
            ) => {
                assert_eq!(source, planned);
                TypeSpecializedIncomingOperand::Payload(TypeSpecializedEnumPayloadSlotID::new(
                    TypeSpecializedEnumCaseID::new(enumeration, source.case().ordinal()),
                    source.ordinal(),
                ))
            }
            _ => panic!("a specialized switch destination preserves planned provenance"),
        })
        .collect::<Vec<_>>();
    assert_eq!(actual.incoming, expected);
}

/// Returns the source binding spelling for declaration-backed debug metadata.
fn declaration_name(
    program: &GenericLIRProgram,
    declaration: GenericLIRDeclarationID,
) -> Option<&str> {
    program
        .declaration(declaration)
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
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
        "{}_lace_specialization_{}",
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
                CanonicalSpecializationValue::CoreScalarType(crate::GenericLIRCoreScalar::Byte) => {
                    fields("core_scalar", ["byte".to_owned()])
                }
                CanonicalSpecializationValue::CoreStringType => fields("core_string", []),
                CanonicalSpecializationValue::TargetCarrierType(carrier) => {
                    fields("t", [target_carrier_code(*carrier).to_owned()])
                }
                CanonicalSpecializationValue::NominalStructType(structure) => {
                    fields("n", [self.nominal_struct_identity(*structure)])
                }
                CanonicalSpecializationValue::NominalEnumType(enumeration) => {
                    fields("n", [self.nominal_enum_identity(*enumeration)])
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
            CanonicalSpecializationTermKind::TargetPointerType {
                constructor,
                pointee,
            } => {
                let constructor = self
                    .source
                    .target_pointer_constructor_declaration(*constructor)
                    .expect("mangled target pointers retain authenticated source metadata");
                fields(
                    "target_pointer",
                    [
                        target_pointer_constructor_code(constructor.kind()).to_owned(),
                        self.term(*pointee),
                    ],
                )
            }
            CanonicalSpecializationTermKind::TupleType { elements } => fields(
                "tuple_type",
                [sequence(elements.iter().map(|element| self.term(*element)))],
            ),
            CanonicalSpecializationTermKind::ArrayType { count, element } => {
                fields("array_type", [self.term(*count), self.term(*element)])
            }
            CanonicalSpecializationTermKind::IntrinsicApplication {
                intrinsic: GenericLIRCompileTimeIntrinsic::AddInteger,
                arguments,
            } => fields(
                "a",
                [sequence(
                    arguments.iter().map(|argument| self.term(*argument)),
                )],
            ),
            CanonicalSpecializationTermKind::FunctionType {
                parameters,
                effects,
                result_type,
            } => {
                let parameters = sequence(parameters.iter().map(|parameter| {
                    let label = parameter.external_label().map_or_else(
                        || "unlabeled".to_owned(),
                        |label| fields("labeled", [identifier_bytes(label)]),
                    );
                    let mode = match parameter.passing_mode() {
                        LIRParameterPassingMode::Value => "value",
                        LIRParameterPassingMode::Inout => "inout",
                    };
                    fields(
                        "parameter",
                        [label, mode.to_owned(), self.term(parameter.type_())],
                    )
                }));
                let effects = if effects.requires_unsafe_authorization() {
                    "unsafe"
                } else {
                    "safe"
                };
                fields(
                    "function_type",
                    [effects.to_owned(), parameters, self.term(*result_type)],
                )
            }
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
                CanonicalRequirementImplementationReference::ForeignFunction(foreign) => {
                    fields("f", [self.foreign_identity(foreign)])
                }
                CanonicalRequirementImplementationReference::CompilerOperation(operation) => {
                    fields("o", [self.compiler_operation_identity(operation)])
                }
                CanonicalRequirementImplementationReference::KernelIntrinsic(intrinsic) => {
                    fields("x", [intrinsic.stable_code().to_owned()])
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

    /// Names a bodyless foreign implementation by its checked semantic and
    /// exact-symbol contract, never by arena position or source span.
    fn foreign_identity(&mut self, id: GenericLIRForeignFunctionDeclarationID) -> String {
        let planned = self
            .plan
            .foreign_functions()
            .iter()
            .find(|foreign| foreign.source() == id)
            .expect("mangled foreign evidence was reserved by specialization planning");
        let declaration = self
            .source
            .foreign_function_declaration(id)
            .expect("mangled foreign evidence belongs to its generic LIR program");
        let binding = declaration.declaration();
        let labels = declaration
            .signature()
            .parameters()
            .iter()
            .map(|parameter| parameter.external_label().map(str::to_owned))
            .collect::<Vec<_>>();
        let parameter_types = planned.parameter_types().to_vec();
        let result_type = planned.return_type();
        let effects = declaration.signature().effects();
        let contract = declaration.linkage().symbol_contract();
        let calling_convention = contract.calling_convention().name().to_owned();
        let symbol = identifier_bytes(contract.symbol().as_str());
        let parameters = sequence(labels.into_iter().zip(parameter_types).map(
            |(label, parameter_type)| {
                let label = label.map_or_else(
                    || "unlabeled".to_owned(),
                    |label| fields("labeled", [identifier_bytes(&label)]),
                );
                let type_ = match parameter_type {
                    PlannedForeignParameterType::Value(type_) => self.term(type_),
                    PlannedForeignParameterType::ByteRegion(kind) => {
                        fields("byte_region", [format!("{kind:?}")])
                    }
                };
                fields("parameter", [label, type_])
            },
        ));
        fields(
            "foreign",
            [
                self.binding_identity(binding),
                if effects.requires_unsafe_authorization() {
                    "unsafe".to_owned()
                } else {
                    "safe".to_owned()
                },
                parameters,
                self.term(result_type),
                calling_convention,
                symbol,
            ],
        )
    }

    /// Names an authenticated compiler operation by compiler-owned operation
    /// kind plus its closed logical signature.
    fn compiler_operation_identity(
        &mut self,
        id: GenericLIRCompilerOperationDeclarationID,
    ) -> String {
        let planned = self
            .plan
            .compiler_operations()
            .iter()
            .find(|operation| operation.source() == id)
            .expect("mangled compiler-operation evidence was reserved by specialization planning");
        let declaration = self
            .source
            .compiler_operation_declaration(id)
            .expect("mangled compiler-operation evidence belongs to its generic LIR program");
        let kind = compiler_operation_code(declaration.kind()).to_owned();
        let labels = declaration
            .parameters()
            .iter()
            .map(|parameter| parameter.external_label().map(str::to_owned))
            .collect::<Vec<_>>();
        let parameter_types = planned.parameter_types().to_vec();
        let result_type = planned.return_type();
        let effects = declaration.effects();
        let parameters = sequence(labels.into_iter().zip(parameter_types).map(
            |(label, parameter_type)| {
                let label = label.map_or_else(
                    || "unlabeled".to_owned(),
                    |label| fields("labeled", [identifier_bytes(&label)]),
                );
                fields("parameter", [label, self.term(parameter_type)])
            },
        ));
        fields(
            "compiler_operation",
            [
                kind,
                if effects.requires_unsafe_authorization() {
                    "unsafe".to_owned()
                } else {
                    "safe".to_owned()
                },
                parameters,
                self.term(result_type),
            ],
        )
    }

    fn generic_identity(&mut self, id: crate::GenericLIRGenericID) -> String {
        let generic = self
            .source
            .generic(id)
            .expect("a mangled generic belongs to its generic LIR program");
        let declaration = generic.declaration();
        let inner_declaration = generic.inner_declaration();
        fields(
            "ge",
            [
                self.binding_identity(declaration),
                self.declaration_identity(inner_declaration),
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

    fn implementation_identity(&mut self, id: crate::GenericLIRImplementationID) -> String {
        let implementation = self
            .source
            .implementation(id)
            .expect("mangled conformance evidence names a source implementation");
        let declaration = implementation.declaration();
        let direct_members = implementation.direct_members().to_vec();
        fields(
            "im",
            [
                self.binding_identity(declaration),
                sequence(
                    direct_members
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
    fn declaration_identity(&mut self, id: GenericLIRDeclarationID) -> String {
        let declaration = self
            .source
            .declaration(id)
            .expect("a mangled declaration belongs to its generic LIR program");
        let kind = declaration.kind();
        let identity = match kind {
            crate::GenericLIRDeclarationKind::Alias => fields("alias", [self.binding_identity(id)]),
            crate::GenericLIRDeclarationKind::Struct(structure) => {
                fields("struct", [self.nominal_struct_identity(structure)])
            }
            crate::GenericLIRDeclarationKind::Enum(enumeration) => {
                fields("enum", [self.nominal_enum_identity(enumeration)])
            }
            crate::GenericLIRDeclarationKind::Function(function) => {
                self.function_identity(function)
            }
            crate::GenericLIRDeclarationKind::ForeignFunction(foreign) => {
                self.foreign_identity(foreign)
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
                fields("ki", [intrinsic.stable_code().to_owned()])
            }
        };
        fields("de", [identity])
    }

    /// Names a nominal type by its lookup domain and source binding.
    ///
    /// Primary source, the prelude, and each exact environment role may own
    /// same-spelled nominal structs. Generic-LIR publication proves each domain
    /// contains at most one struct under a given name. The domain discriminator
    /// plus binding text is therefore injective without process-owned arena IDs;
    /// an environment role's stable name keeps sibling environment domains
    /// distinct from one another as well as from primary and prelude domains.
    ///
    fn nominal_struct_identity(&self, structure: crate::GenericLIRStructID) -> String {
        let definition = self
            .source
            .struct_definition(structure)
            .expect("a mangled nominal type belongs to its generic LIR program");
        self.nominal_declaration_identity(definition.declaration())
    }

    fn nominal_enum_identity(&self, enumeration: crate::GenericLIREnumID) -> String {
        let definition = self
            .source
            .enum_definition(enumeration)
            .expect("a mangled nominal enum belongs to its generic LIR program");
        self.nominal_declaration_identity(definition.declaration())
    }

    fn nominal_declaration_identity(&self, declaration: GenericLIRDeclarationID) -> String {
        let declaration = self
            .source
            .declaration(declaration)
            .expect("a mangled nominal definition resolves its declaration");
        let binding = self
            .source
            .binding(declaration.binding())
            .expect("a mangled nominal declaration resolves its binding");
        let domain = match binding.origin() {
            crate::GenericLIRBindingOrigin::PrimarySource { .. } => "primary-source",
            crate::GenericLIRBindingOrigin::Prelude { .. } => "prelude",
            crate::GenericLIRBindingOrigin::Environment { role, .. } => role.stable_name(),
            crate::GenericLIRBindingOrigin::Synthesized { .. }
            | crate::GenericLIRBindingOrigin::Kernel { .. } => {
                unreachable!(
                    "published nominal structs originate in source, prelude, or environment modules"
                )
            }
        };
        fields(
            "nominal",
            [domain.to_owned(), self.binding_identity(declaration.id())],
        )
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

fn target_carrier_code(carrier: crate::GenericLIRTargetCarrier) -> &'static str {
    match carrier {
        crate::GenericLIRTargetCarrier::CInt => "c-int",
        crate::GenericLIRTargetCarrier::CSize => "c-size",
        crate::GenericLIRTargetCarrier::CRawPointer => "c-raw-pointer",
        crate::GenericLIRTargetCarrier::POSIXSSize => "posix-ssize",
    }
}

fn target_pointer_constructor_code(
    constructor: crate::GenericLIRTargetPointerConstructorKind,
) -> &'static str {
    match constructor {
        crate::GenericLIRTargetPointerConstructorKind::CPtr => "c_ptr",
    }
}

/// Returns the compiler-owned linkage code for an authenticated operation.
fn compiler_operation_code(operation: GenericLIRCompilerOperationKind) -> &'static str {
    match operation {
        GenericLIRCompilerOperationKind::Target(crate::GenericLIRTargetOperationKind::CEqual) => {
            "c_equal"
        }
        GenericLIRCompilerOperationKind::ScalarBoundary(operation) => match operation {
            crate::GenericLIRScalarBoundaryOperation::CoreInt32FromByte => "core_int32_from_byte",
            crate::GenericLIRScalarBoundaryOperation::CoreByteFromInt32 => "core_byte_from_int32",
            crate::GenericLIRScalarBoundaryOperation::CoreInt32FromLaceInt => {
                "core_int32_from_lace_int"
            }
            crate::GenericLIRScalarBoundaryOperation::CIntFromLaceInt => "c_int_from_lace_int",
            crate::GenericLIRScalarBoundaryOperation::CLaceIntFromCInt => "lace_int_from_c_int",
            crate::GenericLIRScalarBoundaryOperation::CSizeFromLaceInt => "c_size_from_lace_int",
            crate::GenericLIRScalarBoundaryOperation::CLaceIntFromCSize => "lace_int_from_c_size",
            crate::GenericLIRScalarBoundaryOperation::POSIXSSizeFromLaceInt => {
                "posix_ssize_from_lace_int"
            }
            crate::GenericLIRScalarBoundaryOperation::POSIXLaceIntFromSSize => {
                "lace_int_from_posix_ssize"
            }
        },
    }
}

#[cfg(test)]
mod tests {
    use lace_literate::TokenRange;
    use lace_sema::{
        check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
        PreludeSyntaxInput, EMBEDDED_KERNEL_SOURCE, EMBEDDED_KERNEL_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    };
    use lace_source::{BytePosition, SourceID, SourceManager};
    use lace_syntax::ModuleSyntax;

    use super::*;
    use crate::generic_cfg_test_support::{
        block_named, body_defined_backedge_program, function_named as generic_function_named,
        generic_diamond_program, BlockPresentation,
    };
    use crate::{plan_monomorphic_specializations, GenericLIRScalarBoundaryOperation};

    fn scalar_program() -> GenericLIRProgram {
        crate::external_callable_test_support::lower_scalar_program(
            "import C\n\
             func to_size(value: Int) -> Core.Result<C.Size, Core.IntegerConversionError> {\n\
                 return C.size(value)\n\
             }\n",
        )
    }

    fn specialized_scalar_operation_index(
        draft: &TypeSpecializationDraft<'_>,
        kind: GenericLIRScalarBoundaryOperation,
    ) -> usize {
        draft
            .compiler_operations
            .iter()
            .position(|operation| {
                operation.kind == GenericLIRCompilerOperationKind::ScalarBoundary(kind)
            })
            .expect("the type-specialization draft retains the requested compiler operation")
    }

    #[test]
    #[should_panic(
        expected = "a type-specialized compiler operation preserves exact planned scalar outcome evidence"
    )]
    fn publication_rejects_scalar_outcome_corruption_at_the_type_specialization_handoff() {
        let program = scalar_program();
        let plan = plan_monomorphic_specializations(&program)
            .expect("the reachable C.size boundary should plan");
        let mut draft = materialize_type_specializations(&program, &plan);
        let index = specialized_scalar_operation_index(
            &draft,
            GenericLIRScalarBoundaryOperation::CSizeFromLaceInt,
        );
        let evidence = draft.compiler_operations[index]
            .scalar_outcome
            .as_mut()
            .expect("C.size retains checked outcome evidence");
        std::mem::swap(
            &mut evidence.below_minimum_case,
            &mut evidence.above_maximum_case,
        );

        draft.assert_structural_invariants();
    }

    #[test]
    #[should_panic(
        expected = "a type-specialized compiler operation preserves exact planned scalar range evidence"
    )]
    fn publication_rejects_scalar_range_corruption_at_the_type_specialization_handoff() {
        let program = scalar_program();
        let plan = plan_monomorphic_specializations(&program)
            .expect("the reachable C.size boundary should plan");
        let mut draft = materialize_type_specializations(&program, &plan);
        let index = specialized_scalar_operation_index(
            &draft,
            GenericLIRScalarBoundaryOperation::CSizeFromLaceInt,
        );
        let range = draft.compiler_operations[index]
            .scalar_range
            .as_mut()
            .expect("C.size retains selected-target range evidence");
        range.destination = range.source;

        draft.assert_structural_invariants();
    }

    #[test]
    fn generic_diamond_identity_and_closed_join_survive_reversed_presentation() {
        let program = generic_diamond_program(BlockPresentation::Reversed);
        let source = generic_function_named(&program, "select");
        let source_entry = block_named(source, "entry");
        let source_true = block_named(source, "when_true");
        let source_false = block_named(source, "when_false");
        let source_join = block_named(source, "join");
        let [source_condition, source_left, source_right] = source.parameters() else {
            panic!("the select template should have three parameters")
        };
        let [source_join_parameter] = source_join.parameters() else {
            panic!("the select join should have one parameter")
        };

        let plan = plan_monomorphic_specializations(&program).expect("the fixture should plan");
        let draft = materialize_type_specializations(&program, &plan);
        let specialized_instances = draft
            .functions
            .iter()
            .filter(|function| function.template == source.id())
            .collect::<Vec<_>>();
        assert_eq!(specialized_instances.len(), 3);

        for specialized in specialized_instances {
            assert_eq!(
                specialized.entry_block_id.index(),
                source_entry.id().index()
            );
            assert_eq!(
                specialized
                    .blocks
                    .iter()
                    .map(|block| block.id.index())
                    .collect::<Vec<_>>(),
                source
                    .blocks()
                    .iter()
                    .map(|block| block.id().index())
                    .collect::<Vec<_>>(),
                "presentation is preserved without being reinterpreted as identity"
            );

            let entry = specialized
                .find_block(TypeSpecializedBlockID::new(
                    specialized.id,
                    source_entry.id().index(),
                ))
                .expect("the specialized entry ID should resolve");
            let when_true = specialized
                .find_block(TypeSpecializedBlockID::new(
                    specialized.id,
                    source_true.id().index(),
                ))
                .expect("the specialized true block ID should resolve");
            let when_false = specialized
                .find_block(TypeSpecializedBlockID::new(
                    specialized.id,
                    source_false.id().index(),
                ))
                .expect("the specialized false block ID should resolve");
            let join = specialized
                .find_block(TypeSpecializedBlockID::new(
                    specialized.id,
                    source_join.id().index(),
                ))
                .expect("the specialized join ID should resolve");
            let [join_parameter] = join.parameters.as_slice() else {
                panic!("the specialized join should retain one parameter")
            };
            assert_eq!(
                join_parameter.value.index(),
                source_join_parameter.value().index()
            );
            assert_eq!(join_parameter.type_, specialized.return_type);

            let TypeSpecializedTerminatorKind::ConditionalBranch {
                condition,
                true_destination,
                false_destination,
            } = &entry.terminator.kind
            else {
                panic!("the specialized entry should retain its conditional branch")
            };
            assert_eq!(condition.index(), source_condition.value().index());
            assert_eq!(true_destination.target, when_true.id);
            assert_eq!(false_destination.target, when_false.id);

            let TypeSpecializedTerminatorKind::Branch(true_destination) =
                &when_true.terminator.kind
            else {
                panic!("the specialized true block should branch to the join")
            };
            assert_eq!(true_destination.target, join.id);
            assert_eq!(
                specialized_incoming_value(&true_destination.incoming[0]).index(),
                source_left.value().index()
            );

            let TypeSpecializedTerminatorKind::Branch(false_destination) =
                &when_false.terminator.kind
            else {
                panic!("the specialized false block should branch to the join")
            };
            assert_eq!(false_destination.target, join.id);
            assert_eq!(
                specialized_incoming_value(&false_destination.incoming[0]).index(),
                source_right.value().index()
            );

            let TypeSpecializedTerminatorKind::Return(returned) = &join.terminator.kind else {
                panic!("the specialized join should return its incoming value")
            };
            assert_eq!(*returned, join_parameter.value);
        }
    }

    #[test]
    fn body_defined_backedge_argument_uses_the_predeclared_exact_value() {
        let program = body_defined_backedge_program(BlockPresentation::Reversed);
        let source = generic_function_named(&program, "loop_shape");
        let source_body = block_named(source, "body");
        let source_header = block_named(source, "header");
        let [source_next] = source_body.instructions() else {
            panic!("the loop body should define its carried value")
        };
        let plan = plan_monomorphic_specializations(&program).expect("the fixture should plan");
        let draft = materialize_type_specializations(&program, &plan);
        let specialized = function_named(&draft, "loop_shape");
        let body = specialized
            .find_block(TypeSpecializedBlockID::new(
                specialized.id,
                source_body.id().index(),
            ))
            .expect("the specialized body ID should resolve");
        let TypeSpecializedTerminatorKind::Branch(destination) = &body.terminator.kind else {
            panic!("the specialized body should retain its backedge")
        };

        assert_eq!(destination.target.index(), source_header.id().index());
        assert_eq!(
            specialized_incoming_value(&destination.incoming[0]).index(),
            source_next.result().index()
        );
        assert_eq!(
            specialized_incoming_value(&destination.incoming[0]),
            body.instructions[0].result
        );
    }

    #[test]
    fn planned_nominal_types_resolve_exactly_without_source_identity_fallback() {
        let program = lower(
            "struct Pair<First, Second> {\n\
                 let first: First\n\
                 let second: Second\n\
             }\n\
             func relay_forward(value: Pair<Int32, Bool>) -> Pair<Int32, Bool> {\n\
                 return value\n\
             }\n\
             func relay_swapped(value: Pair<Bool, Int32>) -> Pair<Bool, Int32> {\n\
                 return value\n\
             }\n\
             func observe() -> Unit { return () }\n",
        );
        let plan =
            plan_monomorphic_specializations(&program).expect("the Pair fixture should plan");
        let draft = materialize_type_specializations(&program, &plan);

        assert_eq!(draft.structs.len(), plan.struct_instances().len());
        for planned in plan.struct_instances() {
            let type_ = TypeSpecializedType::new(planned.key().type_());
            let definition = draft
                .struct_definition_for_type(type_)
                .expect("every planned closed nominal type should resolve");
            assert_eq!(definition.planned_instance, planned.id());
            assert_eq!(definition.source, planned.key().source());
            assert_eq!(definition.type_, type_);
        }

        let unrelated_unit = plan
            .instances()
            .iter()
            .map(|instance| instance.closure().return_type)
            .find(|type_| {
                matches!(
                    plan.term(*type_).map(|term| term.kind()),
                    Some(CanonicalSpecializationTermKind::Concrete(
                        CanonicalSpecializationValue::BuiltinType(
                            crate::GenericLIRBuiltinType::Unit
                        )
                    ))
                )
            })
            .map(TypeSpecializedType::new)
            .expect("the observe root should retain canonical Unit");
        assert!(
            draft.struct_definition_for_type(unrelated_unit).is_none(),
            "a non-nominal term must not resolve through a shared source identity or display name"
        );
    }

    #[test]
    fn cfg_dump_separates_stable_block_identity_from_display_metadata() {
        let program = generic_diamond_program(BlockPresentation::Reversed);
        let plan = plan_monomorphic_specializations(&program).expect("the fixture should plan");
        let dump = crate::dump_type_specialized_lir(&program, &plan);

        for closed_type in ["Bool", "Int32", "Unit"] {
            assert!(dump.contains(&format!(
                "  block block<3>(%3: {closed_type}) [display: join]"
            )));
        }
        assert_eq!(
            dump.matches("    branch_if %0 then block<1>() else block<2>()")
                .count(),
            3
        );
        assert_eq!(dump.matches("    branch block<3>(%1)").count(), 3);
        assert_eq!(dump.matches("    branch block<3>(%2)").count(), 3);
    }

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
            ..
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
        let TypeSpecializedTerminatorKind::Return(returned) = &caller.blocks[0].terminator.kind
        else {
            panic!("the straight-line caller should retain its return terminator")
        };
        assert_eq!(*returned, instruction.result);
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
        let mut encoder = LinkageEncoder {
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

    #[test]
    fn shadowed_structs_preserve_distinct_canonical_and_stable_linkage_identities() {
        let prelude = "struct Value { let fromPrelude: Int32 }\n\
                       alias PreludeValue = Value\n";
        let user = "struct Value { let fromUser: Bool }\n\
                    func keepPrelude(value: PreludeValue) -> PreludeValue { return value }\n\
                    func keepUser(value: Value) -> Value { return value }\n";
        let first = lower_with_custom_prelude(prelude, user);
        let repeated = lower_with_custom_prelude(prelude, user);
        let first_plan = plan_monomorphic_specializations(&first)
            .expect("the nominally typed user functions should plan");
        let repeated_plan = plan_monomorphic_specializations(&repeated)
            .expect("the independently lowered nominally typed functions should plan");
        let first_encoder = LinkageEncoder {
            source: &first,
            plan: &first_plan,
            active_witnesses: HashSet::new(),
        };
        let repeated_encoder = LinkageEncoder {
            source: &repeated,
            plan: &repeated_plan,
            active_witnesses: HashSet::new(),
        };
        let [first_prelude, first_user] = struct_ids_named_by_domain(&first, "Value");
        let [repeated_prelude, repeated_user] = struct_ids_named_by_domain(&repeated, "Value");
        let canonical_nominals = first_plan
            .instances()
            .iter()
            .flat_map(|instance| instance.closure().parameter_types.iter())
            .filter_map(
                |type_| match first_plan.term(*type_).map(|term| term.kind()) {
                    Some(CanonicalSpecializationTermKind::Concrete(
                        CanonicalSpecializationValue::NominalStructType(structure),
                    )) => Some(*structure),
                    _ => None,
                },
            )
            .collect::<HashSet<_>>();

        assert_eq!(
            canonical_nominals,
            HashSet::from([first_prelude, first_user]),
            "planning must preserve both nominal identities after alias normalization"
        );
        assert_ne!(
            first_encoder.nominal_struct_identity(first_prelude),
            first_encoder.nominal_struct_identity(first_user),
            "the lookup domain must disambiguate a shadowed nominal spelling"
        );
        assert_eq!(
            first_encoder.nominal_struct_identity(first_prelude),
            repeated_encoder.nominal_struct_identity(repeated_prelude)
        );
        assert_eq!(
            first_encoder.nominal_struct_identity(first_user),
            repeated_encoder.nominal_struct_identity(repeated_user)
        );
    }

    #[test]
    fn monomorphic_dump_disambiguates_same_named_nominal_definitions_and_references() {
        let prelude = "struct Value { let fromPrelude: Int32 }\n\
                       alias PreludeValue = Value\n";
        let user = "struct Value { let fromUser: Bool }\n\
                    func keepPrelude(value: PreludeValue) -> PreludeValue { return value }\n\
                    func keepUser(value: Value) -> Value { return value }\n";
        let first = lower_with_custom_prelude(prelude, user);
        let repeated = lower_with_custom_prelude(prelude, user);
        let first =
            crate::monomorphize_lir(&first).expect("both shadowed nominal signatures should seal");
        let repeated = crate::monomorphize_lir(&repeated)
            .expect("the repeated shadowed nominal signatures should seal");
        let dump = crate::dump_monomorphic_lir(&first);

        assert_eq!(dump, crate::dump_monomorphic_lir(&repeated));
        assert_eq!(
            dump.matches("struct Value@struct<").count(),
            2,
            "each same-named nominal definition needs one unambiguous dump heading:\n{dump}"
        );
        for (function_name, field_name) in
            [("keepPrelude", "fromPrelude"), ("keepUser", "fromUser")]
        {
            let definition = first
                .struct_definitions()
                .iter()
                .find(|definition| definition.fields()[0].name() == field_name)
                .expect("each lookup domain should retain its exact Value definition");
            let function_heading = dump
                .lines()
                .find(|line| line.starts_with(&format!("function {function_name} ")))
                .expect("each nominal passthrough should appear in the dump");
            assert!(
                function_heading.contains(&format!("Value@struct<{}>", definition.id().index())),
                "the function signature should name its exact nominal identity: {function_heading}"
            );
        }
    }

    /// Finds one same-named prelude/user pair in lookup-domain order.
    ///
    fn struct_ids_named_by_domain(
        program: &GenericLIRProgram,
        name: &str,
    ) -> [crate::GenericLIRStructID; 2] {
        let mut prelude = None;
        let mut user = None;
        for definition in program.struct_definitions() {
            let declaration = program
                .declaration(definition.declaration())
                .expect("the nominal declaration should resolve");
            let binding = program
                .binding(declaration.binding())
                .expect("the nominal binding should resolve");
            if binding.name().text() != Some(name) {
                continue;
            }
            match binding.origin() {
                crate::GenericLIRBindingOrigin::Prelude { .. } => prelude = Some(definition.id()),
                crate::GenericLIRBindingOrigin::PrimarySource { .. } => {
                    user = Some(definition.id())
                }
                crate::GenericLIRBindingOrigin::Environment { .. } => {
                    panic!("the fixture should not contain environment structs")
                }
                crate::GenericLIRBindingOrigin::Synthesized { .. }
                | crate::GenericLIRBindingOrigin::Kernel { .. } => {
                    panic!("the fixture should contain only prelude and primary-source structs")
                }
            }
        }
        [
            prelude.expect("the prelude struct should remain present"),
            user.expect("the user struct should remain present"),
        ]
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
        let fixture = crate::semantic_test_support::StandardKernelModule::parse(
            "type-specialization-unit.lace",
            text,
        );
        let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
            .expect("the type-specialization fixture should pass semantic checking");
        crate::lower_checked_program(&checked)
            .expect("the struct-free specialization fixture should lower to generic LIR")
    }

    fn lower_with_custom_prelude(prelude_text: &str, user_text: &str) -> GenericLIRProgram {
        let mut sources = SourceManager::new();
        let kernel = crate::semantic_test_support::parse_plain_module(
            &mut sources,
            EMBEDDED_KERNEL_SOURCE_NAME,
            EMBEDDED_KERNEL_SOURCE,
        );
        let complete_prelude = format!("{EMBEDDED_PRELUDE_SOURCE}\n{prelude_text}");
        let prelude_id = sources.add_source("<type-specialization-prelude>", complete_prelude);
        let user_id = sources.add_source("type-specialization-user.lace", user_text);
        let prelude = parse_source(&sources, prelude_id);
        let user = parse_source(&sources, user_id);
        let checked = check_modules_with_prelude_and_scraps(
            KernelSyntaxInput::new(&kernel),
            PreludeSyntaxInput::new(&prelude),
            &[ModuleSyntaxInput::new(0, &user)],
            &[],
            &[],
        )
        .expect("same-named user and prelude structs should check in distinct lookup scopes");

        crate::lower_checked_program(&checked)
            .expect("runtime-ready user and prelude structs should lower together")
    }

    fn parse_source(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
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

    fn specialized_incoming_value(
        incoming: &TypeSpecializedIncomingOperand,
    ) -> TypeSpecializedValueID {
        let TypeSpecializedIncomingOperand::Value(value) = incoming else {
            panic!("the ordinary CFG fixture carries only predecessor values")
        };
        *value
    }
}
