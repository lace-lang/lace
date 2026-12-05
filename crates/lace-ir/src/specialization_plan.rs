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
//! exact nominal instances. Enum instances retain complete source payload
//! products and a distinct runtime-possible case subset without choosing tag or
//! payload representation. Closed generic enum applications substitute their
//! rigid payload equations and share one least fixed point over the resulting
//! finite nominal graph. This proves exact recursive cycles uninhabited unless
//! they have a finite base, independently from the later proof that every
//! runtime-possible by-value path has finite storage. A reachable logical switch
//! closes its scrutinee type, exact nominal instance, and runtime case groups so
//! later materialization can rehome every case without repeating type interpretation.
//! A separate worklist closes struct instances' ordered stored fields and
//! transitively discovers every contained nominal type, without copying unused
//! generic-LIR definitions.
//! Generic nominal applications reconstruct their source telescope from the
//! closed specialization key. Nominal keys contain the canonical closed type
//! as well as the source definition, so equal applications share one instance
//! while distinct applications of the same template remain separate.
//!
//! Each function specialization first closes only the facts needed to decide
//! its control-flow reachability. An exact enum switch intersects its source
//! case partition with the cases possible for the closed scrutinee application;
//! empty groups disappear, surviving groups are normalized by source-case
//! identity, and newly untargeted blocks disappear transitively. Only then does
//! planning discover calls and close the runtime definitions in the surviving
//! blocks. A branch which cannot execute therefore cannot make a callable,
//! symbol, aggregate, or block part of the native program.
//!
//! The plan closes the type of every surviving runtime definition, including
//! block parameters, while retaining the source block and value identities that
//! align those facts with generic LIR. The resulting graph lets materialization
//! copy nominal definitions and control flow mechanically without depending on
//! presentation order or repeating substitution closure.
//!
//! Reachability discovery precedes function-body type closure. It follows
//! ordinary calls and selected evidence edges while interning bodyless foreign
//! and compiler-provided callables in first-reachability order. Those
//! declarations own closed logical signatures and, for foreign functions,
//! exact symbol contracts, but no function instance, root, executable body, or
//! recursive body edge. Direct calls and positional witness targets therefore
//! share one callable identity without making a bodyless declaration
//! masquerade as Lace-defined code.
//! Incoming edges need no redundant type record. An existing-value operand
//! names a definition whose closed type is already recorded in the same
//! function closure; a payload operand names a slot whose closed type belongs
//! to the reserved enum instance. In both cases the destination parameter
//! records the required closed type independently.
//!
//! Function closure preserves both sides of the direct-`inout` convention.
//! Parameter modes remain identity-bearing metadata, the source-visible
//! logical result closes independently, and the executable result closes the
//! hidden tuple that carries every final `inout` value. Calls continue to use
//! ordinary positional SSA operands and results, so planning needs no pointer
//! representation or aliasing contract.
//!
//! Authenticated `Core.String` remains one closed logical leaf, but its native
//! descriptor contains a Lace `Int` code-unit count. Runtime-type reachability
//! therefore requires the selected Lace data layout at every String signature,
//! block parameter, instruction result, and containing aggregate—even when no
//! literal occurs. This source-anchored planning check prevents a missing
//! target capability from reaching monomorphic sealing or LLVM layout.
//! Planning otherwise preserves each literal's exact payload/count pair and
//! each code-unit bounds obligation without choosing byte storage, exposing an
//! address, or creating a foreign projection.
//!
//! Structural tuples and fixed Arrays remain recursive canonical terms. Closing
//! a term is independent from runtime reachability because the same shape can
//! appear only as generic specialization data or payload metadata for an
//! impossible case. Array closure preserves the compact `(N, T)` identity and
//! requires `N` to become one concrete nonnegative target-`Int` value before
//! native publication. Logical closure always retains `T`; runtime-layout
//! closure follows it only when `N` is positive, so `Array<0, T>` can name its
//! exact element type without demanding a carrier for `T`. A reachable index
//! check adds a stricter obligation: planning closes its count and optional
//! normalized index together, rejects a zero-count or statically invalid
//! specialization at the source index, and publishes either a concrete bounds
//! proof or an explicit runtime-guard requirement. Element selection and
//! functional update reuse that check result, so deferred evidence cannot
//! escape into an executable draft.
//!
//! A call-scoped foreign byte region adds a related two-bound obligation.
//! Planning closes the exact source type while retaining its Array-or-String
//! discriminant. An Array closes `N` and validates every retained literal start
//! or count against that concrete extent; either partial fact may prove the
//! specialization impossible even while its peer remains dynamic. A String
//! never carries deferred extent evidence because its runtime descriptor owns
//! the count. A complete valid pair becomes exact known evidence; every
//! remaining valid combination becomes an explicit runtime guard. No case
//! introduces a capability value, pointer, or address-shaped term.
//!
//! Runtime structural shapes share one child-first dependency ledger across
//! tuples and Arrays. Runtime type closure separately follows physical
//! containment edges, reserves nominal leaves, and records which structural
//! identities need carriers. The sealed IR can therefore retain the complete
//! logical inventory while giving the backend explicit evidence only for
//! shapes whose reachable runtime uses require physical layout.

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_sema::ForeignByteRegionKind;
use lace_source::Span;
use lace_target::{LaceIntegerLayout, TargetDescription};

use crate::{
    GenericLIRArrayBoundsEvidence, GenericLIRBinderID, GenericLIRBlockID, GenericLIRBuiltinType,
    GenericLIRCallableReference, GenericLIRCompileTimeIntrinsic, GenericLIRCompileTimeTermID,
    GenericLIRCompileTimeTermKind, GenericLIRCompileTimeTermType,
    GenericLIRCompilerOperationDeclarationID, GenericLIRConcreteValue,
    GenericLIRConformanceRequirementID, GenericLIRConformanceWitnessID, GenericLIRDeclarationID,
    GenericLIRDeclarationKind, GenericLIREnumCaseID, GenericLIREnumID, GenericLIREnumPayloadSlotID,
    GenericLIREvidence, GenericLIRFieldID, GenericLIRForeignByteRegionBoundsEvidence,
    GenericLIRForeignFunctionDeclarationID, GenericLIRFunction, GenericLIRFunctionID,
    GenericLIRGenericID, GenericLIRImplementationID, GenericLIRIncomingOperand,
    GenericLIRInstructionKind, GenericLIRKernelIntrinsic, GenericLIRProgram,
    GenericLIRProtocolConstructorID, GenericLIRRequirementImplementationReference,
    GenericLIRScalarBoundaryOutcomeEvidence, GenericLIRScalarBoundaryRangeEvidence,
    GenericLIRStructID, GenericLIRSubstitutionEnvironmentID, GenericLIRSubstitutionEnvironmentKind,
    GenericLIRTerminatorKind, GenericLIRType, GenericLIRValueID, LIRCallableEffects,
    LIRForeignSymbolContract, LIRParameterPassingMode, MonomorphizationPlanningError,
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
    /// Identifies one reachable bodyless foreign declaration.
    PlannedForeignFunctionID
);
define_plan_id!(
    /// Identifies one reachable authenticated compiler operation.
    PlannedCompilerOperationID
);
define_plan_id!(
    /// Identifies one canonical exact-symbol contract used by reachable declarations.
    PlannedForeignSymbolContractID
);
define_plan_id!(
    /// Identifies one closed nominal enum instance required by reachable code.
    PlannedEnumInstanceID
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
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum PlannedCallable {
    /// One reachable specialization of a Lace-defined function body.
    Function(PlannedFunctionInstanceID),
    /// One reachable bodyless foreign declaration.
    ForeignFunction(PlannedForeignFunctionID),
    /// One reachable authenticated compiler operation.
    CompilerOperation(PlannedCompilerOperationID),
    /// One compiler-known operation with no Lace definition.
    KernelIntrinsic(GenericLIRKernelIntrinsic),
}

/// One bodyless callable in the plan's global first-reachability ledger.
///
/// This narrower identity excludes Lace-defined functions and kernel
/// intrinsics by construction. It therefore makes the public external ledger
/// truthful without asking clients to rely on a publication-time invariant.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum PlannedExternalCallable {
    /// A reachable bodyless foreign declaration.
    ForeignFunction(PlannedForeignFunctionID),
    /// A reachable authenticated compiler operation.
    CompilerOperation(PlannedCompilerOperationID),
}

impl PlannedExternalCallable {
    /// Widens this external-only identity for an ordinary call or evidence edge.
    pub(crate) const fn as_callable(self) -> PlannedCallable {
        match self {
            Self::ForeignFunction(id) => PlannedCallable::ForeignFunction(id),
            Self::CompilerOperation(id) => PlannedCallable::CompilerOperation(id),
        }
    }

    /// Narrows an ordinary planned target exactly when it is bodyless.
    const fn from_callable(callable: PlannedCallable) -> Option<Self> {
        match callable {
            PlannedCallable::ForeignFunction(id) => Some(Self::ForeignFunction(id)),
            PlannedCallable::CompilerOperation(id) => Some(Self::CompilerOperation(id)),
            PlannedCallable::Function(_) | PlannedCallable::KernelIntrinsic(_) => None,
        }
    }
}

/// The first reachable graph edge that selected one bodyless callable.
///
/// External declarations are not roots and own no executable body. Their
/// origin nevertheless records whether an instruction or closed evidence table
/// first made the declaration relevant, both to define deterministic inventory
/// order and to retain a source anchor for later readiness diagnostics.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlannedExternalCallableOrigin {
    /// An ordinary call instruction selected the declaration directly.
    Call {
        caller: PlannedFunctionInstanceID,
        instruction: GenericLIRValueID,
        source_span: Option<Span>,
    },
    /// A closed conformance table selected the declaration positionally.
    Evidence {
        consumer: PlannedFunctionInstanceID,
        witness: CanonicalSpecializationWitnessID,
        source_span: Option<Span>,
    },
}

impl PlannedExternalCallableOrigin {
    /// Returns the best source edge that introduced the callable.
    pub const fn source_span(self) -> Option<Span> {
        match self {
            Self::Call { source_span, .. } | Self::Evidence { source_span, .. } => source_span,
        }
    }
}

/// One reachable foreign declaration with its closed logical signature.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlannedForeignParameterType {
    /// One ordinary closed runtime value type.
    Value(CanonicalSpecializationTermID),
    /// One non-first-class call-scoped region capability.
    ByteRegion(ForeignByteRegionKind),
}

/// One reachable foreign declaration with its closed logical signature.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlannedForeignFunction {
    id: PlannedForeignFunctionID,
    source: GenericLIRForeignFunctionDeclarationID,
    display_name: String,
    origin: PlannedExternalCallableOrigin,
    parameter_types: Vec<PlannedForeignParameterType>,
    return_type: CanonicalSpecializationTermID,
    symbol_contract: PlannedForeignSymbolContractID,
}

impl PlannedForeignFunction {
    /// Returns this declaration's identity in the owning plan.
    pub const fn id(&self) -> PlannedForeignFunctionID {
        self.id
    }

    /// Returns the exact generic-LIR declaration that entered reachability.
    pub const fn source(&self) -> GenericLIRForeignFunctionDeclarationID {
        self.source
    }

    /// Returns the source-facing Lace name used in diagnostics and dumps.
    pub fn display_name(&self) -> &str {
        &self.display_name
    }

    /// Returns the first graph edge that made the declaration reachable.
    pub const fn origin(&self) -> PlannedExternalCallableOrigin {
        self.origin
    }

    /// Returns closed logical parameter types, including direct Unit values.
    pub fn parameter_types(&self) -> &[PlannedForeignParameterType] {
        &self.parameter_types
    }

    /// Returns the closed logical result type, including direct Unit.
    pub const fn return_type(&self) -> CanonicalSpecializationTermID {
        self.return_type
    }

    /// Returns the canonical exact-symbol contract used by this declaration.
    pub const fn symbol_contract(&self) -> PlannedForeignSymbolContractID {
        self.symbol_contract
    }
}

/// One reachable compiler operation with its closed authenticated signature.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlannedCompilerOperation {
    id: PlannedCompilerOperationID,
    source: GenericLIRCompilerOperationDeclarationID,
    origin: PlannedExternalCallableOrigin,
    parameter_types: Vec<CanonicalSpecializationTermID>,
    return_type: CanonicalSpecializationTermID,
    scalar_outcome: Option<GenericLIRScalarBoundaryOutcomeEvidence>,
    scalar_range: Option<GenericLIRScalarBoundaryRangeEvidence>,
}

impl PlannedCompilerOperation {
    /// Returns this operation's identity in the owning plan.
    pub const fn id(&self) -> PlannedCompilerOperationID {
        self.id
    }

    /// Returns the exact generic-LIR operation that entered reachability.
    pub const fn source(&self) -> GenericLIRCompilerOperationDeclarationID {
        self.source
    }

    /// Returns the first graph edge that made the operation reachable.
    pub const fn origin(&self) -> PlannedExternalCallableOrigin {
        self.origin
    }

    /// Returns closed logical parameter types, including direct Unit values.
    pub fn parameter_types(&self) -> &[CanonicalSpecializationTermID] {
        &self.parameter_types
    }

    /// Returns the closed logical result type, including direct Unit.
    pub const fn return_type(&self) -> CanonicalSpecializationTermID {
        self.return_type
    }

    /// Returns exact constructors retained for a checked scalar conversion result.
    ///
    /// Only checked scalar boundaries carry this evidence. Total scalar
    /// observations and target-family operations return `None`.
    pub const fn scalar_outcome(&self) -> Option<GenericLIRScalarBoundaryOutcomeEvidence> {
        self.scalar_outcome
    }

    /// Returns exact selected-target range evidence retained for a scalar boundary.
    ///
    /// Every scalar boundary, including a total observation, carries this
    /// evidence. Target-family operations return `None`.
    pub const fn scalar_range(&self) -> Option<GenericLIRScalarBoundaryRangeEvidence> {
        self.scalar_range
    }
}

/// One exact-symbol contract shared by compatible reachable declarations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlannedForeignSymbolContract {
    id: PlannedForeignSymbolContractID,
    contract: LIRForeignSymbolContract,
    first_declaration: PlannedForeignFunctionID,
}

impl PlannedForeignSymbolContract {
    /// Returns this contract's canonical identity in the owning plan.
    pub const fn id(&self) -> PlannedForeignSymbolContractID {
        self.id
    }

    /// Returns the checked target, calling-convention, symbol, and ABI facts.
    pub const fn contract(&self) -> &LIRForeignSymbolContract {
        &self.contract
    }

    /// Returns the first reachable declaration that established inventory order.
    pub const fn first_declaration(&self) -> PlannedForeignFunctionID {
        self.first_declaration
    }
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

/// Planner-closed facts for the surviving subset of one source template body.
///
/// Materialization consumes these answers instead of rebuilding a substitution
/// context and risking a second, divergent notion of normalization. `blocks`
/// contains exactly the specialization-specific CFG reachable from the source
/// entry; absence is therefore a semantic pruning decision rather than omitted
/// presentation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PlannedFunctionClosure {
    pub(crate) parameter_types: Vec<CanonicalSpecializationTermID>,
    pub(crate) logical_result_type: CanonicalSpecializationTermID,
    pub(crate) return_type: CanonicalSpecializationTermID,
    pub(crate) blocks: Vec<PlannedBlockClosure>,
}

/// Planner-closed facts aligned with one exact reachable source basic block.
///
/// The source ID anchors the facts independently of block presentation. Its
/// parameter and instruction vectors retain the source block's internal order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PlannedBlockClosure {
    pub(crate) source_block: GenericLIRBlockID,
    pub(crate) parameters: Vec<PlannedBlockParameterClosure>,
    pub(crate) instructions: Vec<PlannedInstructionClosure>,
    pub(crate) terminator: PlannedTerminatorClosure,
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
    pub(crate) enum_case_construction: Option<PlannedEnumCaseConstruction>,
    /// Closed Array identity retained by one structural `.count` operation.
    pub(crate) array_count_type: Option<CanonicalSpecializationTermID>,
    /// Closed Array identity and discharged obligation for one index check.
    pub(crate) array_index_check: Option<PlannedArrayIndexCheck>,
    /// Closed source identity and discharged obligation for one region check.
    pub(crate) foreign_byte_region_check: Option<PlannedForeignByteRegionCheck>,
    /// Closed source types for one ForeignCall's region operands, in region order.
    pub(crate) foreign_byte_region_source_types: Vec<CanonicalSpecializationTermID>,
    /// Closed Array identity used by one payload selection or functional update.
    pub(crate) array_element_operation_type: Option<CanonicalSpecializationTermID>,
}

/// Specialization-complete meaning for one reachable Array index check.
///
/// The generic operation still owns its runtime index value. This record owns
/// only the compile-time facts planning must close exactly once: the structural
/// Array identity and a bounds decision from which the deferred state has been
/// eliminated.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct PlannedArrayIndexCheck {
    pub(crate) array_type: CanonicalSpecializationTermID,
    pub(crate) bounds_evidence: PlannedArrayBoundsEvidence,
}

/// A bounds obligation that is ready for executable materialization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PlannedArrayBoundsEvidence {
    /// Specialization proved one exact ordinal lies within the closed Array.
    KnownInBounds { index: i128 },
    /// The runtime target-`Int` operand must be checked before selection.
    RuntimeGuardRequired,
}

/// Specialization-complete facts for one foreign byte-region bounds check.
///
/// The source term is closed exactly once under the containing function key.
/// An Array closes any deferred extent; a String already carries either exact
/// semantic proof or a runtime descriptor-count obligation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct PlannedForeignByteRegionCheck {
    /// Closed Array or String source term checked by this instruction.
    pub(crate) source_type: CanonicalSpecializationTermID,
    /// Final static proof or executable guard requirement.
    pub(crate) bounds_evidence: PlannedForeignByteRegionBoundsEvidence,
}

/// A byte-region bounds obligation ready for executable materialization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PlannedForeignByteRegionBoundsEvidence {
    /// Both exact bounds were proved against the closed source extent.
    KnownInBounds { start: i128, count: i128 },
    /// At least one runtime operand requires the complete native guard.
    RuntimeGuardRequired,
}

/// Resolves the planned closed type aligned with one exact source SSA value.
fn planned_value_type(
    function: &GenericLIRFunction,
    closure: &PlannedFunctionClosure,
    value: GenericLIRValueID,
) -> CanonicalSpecializationTermID {
    assert_eq!(
        value.function(),
        function.id(),
        "a planned value lookup stays within its source function"
    );
    if let Some((_, type_)) = function
        .parameters()
        .iter()
        .zip(&closure.parameter_types)
        .find(|(parameter, _)| parameter.value() == value)
    {
        return *type_;
    }
    for closed_block in &closure.blocks {
        let block = function
            .find_block(closed_block.source_block)
            .expect("a planned block belongs to its source function");
        if let Some((_, closed)) = block
            .parameters()
            .iter()
            .zip(&closed_block.parameters)
            .find(|(parameter, _)| parameter.value() == value)
        {
            return closed.type_;
        }
        if let Some((_, closed)) = block
            .instructions()
            .iter()
            .zip(&closed_block.instructions)
            .find(|(instruction, _)| instruction.result() == value)
        {
            return closed.result_type;
        }
    }
    panic!("every planned switch value has one aligned closed definition")
}

/// Exact nominal meaning retained for one enum case construction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PlannedEnumCaseConstruction {
    pub(crate) enumeration: PlannedEnumInstanceID,
    pub(crate) case: GenericLIREnumCaseID,
    pub(crate) slots: Vec<crate::GenericLIREnumPayloadSlotID>,
}

/// Planner-closed meaning derived from one exact generic-LIR terminator.
///
/// Ordinary transfers need no type-level evidence after their function values
/// are closed. A surviving logical enum switch additionally retains the planned
/// nominal instance and its runtime-possible source cases. A switch with no
/// possible group becomes explicit uninhabited termination over the original
/// scrutinee.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum PlannedTerminatorClosure {
    Return,
    Branch,
    ConditionalBranch,
    SwitchEnum(PlannedEnumSwitchClosure),
    Unreachable { source: GenericLIRValueID },
    Trap,
}

/// Exact nominal meaning retained for one complete runtime enum switch.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PlannedEnumSwitchClosure {
    pub(crate) source_scrutinee: GenericLIRValueID,
    pub(crate) enumeration: PlannedEnumInstanceID,
    pub(crate) case_groups: Vec<PlannedEnumSwitchCaseGroup>,
}

/// One surviving source case partition and its exact edge-value provenance.
///
/// `source_target` is the group's stable coordinate in the source CFG. Planning
/// retains that target and the source case identities rather than relying on a
/// vector position. The specialized draft consumes this closed contract
/// alongside the reserved nominal enum instance, which prevents payload
/// ordinals from being interpreted under an unrelated equal-shaped enum.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PlannedEnumSwitchCaseGroup {
    pub(crate) source_target: GenericLIRBlockID,
    pub(crate) cases: Vec<GenericLIREnumCaseID>,
    pub(crate) incoming: Vec<PlannedIncomingOperand>,
}

/// The source-level origin of one planned switch destination parameter.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PlannedIncomingOperand {
    /// One SSA value available before the switch edge executes.
    Value(GenericLIRValueID),
    /// One exact payload slot produced by selecting the group's single case.
    Payload(GenericLIREnumPayloadSlotID),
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

/// A canonical runtime enum type paired with its source definition.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct PlannedEnumSpecializationKey {
    source: GenericLIREnumID,
    type_: CanonicalSpecializationTermID,
}

impl PlannedEnumSpecializationKey {
    /// Returns the generic-LIR definition being specialized.
    pub const fn source(self) -> GenericLIREnumID {
        self.source
    }

    /// Returns the canonical closed term denoting this nominal instance.
    pub const fn type_(self) -> CanonicalSpecializationTermID {
        self.type_
    }
}

/// The closed type of one exact source payload slot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PlannedEnumPayloadSlotClosure {
    source: crate::GenericLIREnumPayloadSlotID,
    type_: CanonicalSpecializationTermID,
}

impl PlannedEnumPayloadSlotClosure {
    /// Returns the owner-qualified generic-LIR payload-slot identity.
    pub const fn source(self) -> crate::GenericLIREnumPayloadSlotID {
        self.source
    }

    /// Returns the payload type closed under the owning enum instance.
    pub const fn type_(self) -> CanonicalSpecializationTermID {
        self.type_
    }
}

/// One exact source case retained in a planned enum instance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlannedEnumCaseClosure {
    source: GenericLIREnumCaseID,
    payload: Vec<PlannedEnumPayloadSlotClosure>,
}

impl PlannedEnumCaseClosure {
    /// Returns the owner-qualified generic-LIR case identity.
    pub const fn source(&self) -> GenericLIREnumCaseID {
        self.source
    }

    /// Returns the complete source-ordered closed payload product.
    pub fn payload(&self) -> &[PlannedEnumPayloadSlotClosure] {
        &self.payload
    }
}

/// One reachable nominal enum and its distinct source/runtime inventories.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlannedEnumInstance {
    id: PlannedEnumInstanceID,
    key: PlannedEnumSpecializationKey,
    cases: Option<Vec<PlannedEnumCaseClosure>>,
    runtime_possible_cases: Vec<GenericLIREnumCaseID>,
    metadata_identity_closure_complete: bool,
    runtime_reachability_closed: bool,
}

impl PlannedEnumInstance {
    /// Returns this instance's identity in the owning plan.
    pub const fn id(&self) -> PlannedEnumInstanceID {
        self.id
    }

    /// Returns the source definition and canonical closed type.
    pub const fn key(&self) -> PlannedEnumSpecializationKey {
        self.key
    }

    /// Returns cases in source definition order.
    pub fn cases(&self) -> &[PlannedEnumCaseClosure] {
        self.cases
            .as_deref()
            .expect("every published enum instance has closed source cases")
    }

    /// Returns source-ordered cases that may contribute runtime values.
    ///
    /// Positions in this slice are closure order only; they are not physical
    /// tags and do not replace the case IDs' source ordinals.
    pub fn runtime_possible_cases(&self) -> &[GenericLIREnumCaseID] {
        &self.runtime_possible_cases
    }

    /// Returns whether reachable runtime use requires this enum carrier.
    ///
    /// Complete payload metadata may reserve an enum solely to preserve the
    /// type of an impossible outer case. Such an instance remains part of the
    /// logical plan but must not force a backend layout.
    pub const fn requires_runtime_layout(&self) -> bool {
        self.runtime_reachability_closed
    }
}

/// A canonical runtime type paired with the source nominal definition it closes.
///
/// The closed type term, rather than the source definition alone, is the
/// specialization key. A generic source template can therefore produce
/// several instances while equal closed applications share one plan identity.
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
    metadata_identity_closure_complete: bool,
    runtime_reachability_closed: bool,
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

    /// Returns whether reachable runtime use requires this struct carrier.
    ///
    /// A false result identifies complete representational metadata retained
    /// only through an impossible enum payload. The backend must preserve its
    /// logical identity without attempting to realize its fields physically.
    pub const fn requires_runtime_layout(&self) -> bool {
        self.runtime_reachability_closed
    }
}

/// A closed compile-time value proven representable by the current runtime IR.
///
/// Readiness performs this classification once, at the symbolic-to-runtime
/// boundary. Later materialization may therefore be mechanical and cannot
/// accidentally preserve an arbitrary compile-time term as executable work.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PlannedRuntimeMaterialization {
    /// One target-selected ordinary Lace integer.
    Int {
        source_term: CanonicalSpecializationTermID,
        value: i128,
    },
    /// One target-independent signed 32-bit integer.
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
    /// One authenticated ordinary Core scalar type identity.
    CoreScalarType(crate::GenericLIRCoreScalar),
    /// The authenticated immutable Core.String runtime type identity.
    CoreStringType,
    /// One closed target-carrier type identity with no copied ABI layout.
    TargetCarrierType(crate::GenericLIRTargetCarrier),
    /// A closed enum type retaining its nominal generic-LIR identity.
    NominalEnumType(GenericLIREnumID),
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
    passing_mode: LIRParameterPassingMode,
    type_: CanonicalSpecializationTermID,
}

impl CanonicalFunctionTypeParameter {
    /// Returns the exact external label, or `None` for an unlabeled slot.
    ///
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the closed slot's identity-bearing transfer contract.
    ///
    pub const fn passing_mode(&self) -> LIRParameterPassingMode {
        self.passing_mode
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
    /// One nonempty structural tuple type with ordered closed element types.
    ///
    /// Empty tuple syntax has already canonicalized to `Unit`; retaining only
    /// nonempty shapes here keeps that language identity exact while preserving
    /// singleton and all-Unit tuples as distinct types.
    TupleType {
        elements: Vec<CanonicalSpecializationTermID>,
    },
    /// One closed compact fixed-array type.
    ///
    /// `count` remains a canonical term so specialization identity preserves
    /// the exact target-`Int` value. Runtime reachability separately proves it
    /// is concrete and nonnegative before monomorphic publication.
    ArrayType {
        count: CanonicalSpecializationTermID,
        element: CanonicalSpecializationTermID,
    },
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
/// their enclosing binders. Foreign declarations and compiler operations have
/// closed logical signatures already, so their program-owned identities cross
/// this boundary without an invented substitution frame. Reachability interns
/// each such identity directly as the corresponding [`PlannedCallable`].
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
    CompilerOperation(GenericLIRCompilerOperationDeclarationID),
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
    foreign_functions: Vec<PlannedForeignFunction>,
    compiler_operations: Vec<PlannedCompilerOperation>,
    foreign_symbol_contracts: Vec<PlannedForeignSymbolContract>,
    external_callables: Vec<PlannedExternalCallable>,
    enums: Vec<PlannedEnumInstance>,
    structs: Vec<PlannedStructInstance>,
    structural_types: Vec<CanonicalSpecializationTermID>,
    runtime_layout_structural_types: HashSet<CanonicalSpecializationTermID>,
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

    /// Returns reachable foreign declarations in first-reachability order.
    pub fn foreign_functions(&self) -> &[PlannedForeignFunction] {
        &self.foreign_functions
    }

    /// Resolves a foreign identity only in its exact owning plan.
    pub fn foreign_function(
        &self,
        id: PlannedForeignFunctionID,
    ) -> Option<&PlannedForeignFunction> {
        (id.owner == self.id)
            .then(|| self.foreign_functions.get(id.index))
            .flatten()
            .filter(|foreign| foreign.id == id)
    }

    /// Returns reachable compiler operations in first-reachability order.
    pub fn compiler_operations(&self) -> &[PlannedCompilerOperation] {
        &self.compiler_operations
    }

    /// Resolves a compiler-operation identity only in its exact owning plan.
    pub fn compiler_operation(
        &self,
        id: PlannedCompilerOperationID,
    ) -> Option<&PlannedCompilerOperation> {
        (id.owner == self.id)
            .then(|| self.compiler_operations.get(id.index))
            .flatten()
            .filter(|operation| operation.id == id)
    }

    /// Returns canonical reachable exact-symbol contracts in first-use order.
    pub fn foreign_symbol_contracts(&self) -> &[PlannedForeignSymbolContract] {
        &self.foreign_symbol_contracts
    }

    /// Resolves a canonical exact-symbol contract in this plan.
    pub fn foreign_symbol_contract(
        &self,
        id: PlannedForeignSymbolContractID,
    ) -> Option<&PlannedForeignSymbolContract> {
        (id.owner == self.id)
            .then(|| self.foreign_symbol_contracts.get(id.index))
            .flatten()
            .filter(|contract| contract.id == id)
    }

    /// Returns both external kinds in deterministic global discovery order.
    pub fn external_callables(&self) -> &[PlannedExternalCallable] {
        &self.external_callables
    }

    /// Returns reachable enum instances in stable reservation order.
    pub fn enum_instances(&self) -> &[PlannedEnumInstance] {
        &self.enums
    }

    /// Resolves an enum instance only within this exact plan.
    pub fn enum_instance(&self, id: PlannedEnumInstanceID) -> Option<&PlannedEnumInstance> {
        (id.owner == self.id)
            .then(|| self.enums.get(id.index))
            .flatten()
            .filter(|enumeration| enumeration.id == id)
    }

    /// Resolves the enum instance denoted by one plan-owned closed type.
    pub fn enum_instance_for_type(
        &self,
        type_: CanonicalSpecializationTermID,
    ) -> Option<&PlannedEnumInstance> {
        self.term(type_)?;
        self.enums
            .iter()
            .find(|instance| instance.key.type_ == type_)
    }

    /// Returns reachable nominal instances in stable reservation order.
    ///
    /// This is the transitive closure of types used by reachable functions and
    /// their stored fields, not an inventory of every unused generic-LIR struct.
    pub fn struct_instances(&self) -> &[PlannedStructInstance] {
        &self.structs
    }

    /// Returns tuple and Array shapes in deterministic child-first order.
    pub(crate) fn structural_types(&self) -> &[CanonicalSpecializationTermID] {
        &self.structural_types
    }

    /// Returns whether one retained structural shape occurs in executable storage.
    pub(crate) fn structural_type_requires_runtime_layout(
        &self,
        type_: CanonicalSpecializationTermID,
    ) -> bool {
        self.runtime_layout_structural_types.contains(&type_)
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

/// Discovers the finite closed graph required by native publication.
///
/// The graph contains Lace-defined function and nominal instances plus
/// reachable bodyless callables and canonical foreign-symbol contracts. The
/// request is atomic: a residual binder, abstract witness, recursively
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

/// Resolves the nominal Struct layer wrapped by one Generic declaration.
///
/// Generic applications retain the outer declaration because it owns their
/// telescope. Native layout identity remains attached to the inner Struct
/// layer, so planning uses this checked chain rather than a name or index
/// convention to recover the source template.
fn struct_source_for_generic_declaration(
    program: &GenericLIRProgram,
    declaration: GenericLIRDeclarationID,
) -> Option<GenericLIRStructID> {
    let declaration = program.declaration(declaration)?;
    let GenericLIRDeclarationKind::Generic(generic_id) = declaration.kind() else {
        return None;
    };
    let generic = program.generic(generic_id)?;
    let inner = program.declaration(generic.inner_declaration())?;
    let GenericLIRDeclarationKind::Struct(structure) = inner.kind() else {
        return None;
    };
    Some(structure)
}

/// Resolves the nominal Enum layer wrapped by one Generic declaration.
///
/// A closed application names the outer telescope as its declaration but keeps
/// case and payload identity on the inner enum. Planning follows this checked
/// declaration edge instead of inferring the source enum from an arena
/// position or display name.
fn enum_source_for_generic_declaration(
    program: &GenericLIRProgram,
    declaration: GenericLIRDeclarationID,
) -> Option<GenericLIREnumID> {
    let declaration = program.declaration(declaration)?;
    let GenericLIRDeclarationKind::Generic(generic_id) = declaration.kind() else {
        return None;
    };
    let generic = program.generic(generic_id)?;
    let inner = program.declaration(generic.inner_declaration())?;
    let GenericLIRDeclarationKind::Enum(enumeration) = inner.kind() else {
        return None;
    };
    Some(enumeration)
}

/// One nominal source template active on a by-value containment path.
///
/// Source template identity, rather than a particular closed application,
/// catches expanding generic recursion. Distinguishing structs from enums keeps
/// equal arena ordinals unrelated while allowing one proof to span both kinds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum AggregateTemplate {
    Enum(GenericLIREnumID),
    Struct(GenericLIRStructID),
}

/// One exact planned instance active during metadata-identity closure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum MetadataAggregateInstance {
    Enum(PlannedEnumInstanceID),
    Struct(PlannedStructInstanceID),
}

/// One monotone finite-construction equation over canonical closed types.
///
/// Products require every component, sums require one complete alternative,
/// and an ordinary runtime carrier contributes an immediate construction.
/// Starting from the empty set and repeatedly applying these equations yields
/// the least fixed point, so a recursive nominal cycle needs a finite base
/// before any case on that cycle can occur.
#[derive(Clone, Debug)]
enum PlannedTypeInhabitationRule {
    ImmediatePossibility,
    Product(Vec<CanonicalSpecializationTermID>),
    Sum(Vec<Vec<CanonicalSpecializationTermID>>),
}

impl PlannedTypeInhabitationRule {
    /// Reports whether current fixed-point evidence constructs this type.
    fn may_have_construction(&self, inhabited: &HashSet<CanonicalSpecializationTermID>) -> bool {
        match self {
            Self::ImmediatePossibility => true,
            Self::Product(elements) => elements.iter().all(|element| inhabited.contains(element)),
            Self::Sum(cases) => cases
                .iter()
                .any(|case| case.iter().all(|element| inhabited.contains(element))),
        }
    }
}

/// Recomputes exact application-specific enum inhabitation from plan data.
///
/// This function is deliberately independent of each enum's published
/// `runtime_possible_cases`. Planning uses the result for publication, while
/// validation recomputes it to reject added, removed, or reordered cases.
/// Source Generic LIR remains an upper bound on every enum equation: a case
/// disproved before specialization cannot become evidence that inhabits a
/// dependent closed type.
fn expected_runtime_possible_enum_cases(
    program: &GenericLIRProgram,
    terms: &[CanonicalSpecializationTerm],
    enums: &[PlannedEnumInstance],
    structs: &[PlannedStructInstance],
) -> Vec<Vec<GenericLIREnumCaseID>> {
    let rules = terms
        .iter()
        .map(|term| {
            (
                term.id(),
                inhabitation_rule_for_planned_type(program, terms, enums, structs, term.id()),
            )
        })
        .collect::<Vec<_>>();
    let mut inhabited = HashSet::new();
    loop {
        let newly_inhabited = rules
            .iter()
            .filter(|(type_, rule)| {
                !inhabited.contains(type_) && rule.may_have_construction(&inhabited)
            })
            .map(|(type_, _)| *type_)
            .collect::<Vec<_>>();
        if newly_inhabited.is_empty() {
            break;
        }
        inhabited.extend(newly_inhabited);
    }

    enums
        .iter()
        .map(|enumeration| {
            let source_upper_bound = program
                .enum_definition(enumeration.key.source)
                .expect("a planned enum retains its Generic-LIR source")
                .runtime_possible_cases();
            enumeration
                .cases()
                .iter()
                .filter(|case| {
                    source_upper_bound.contains(&case.source())
                        && case
                            .payload()
                            .iter()
                            .all(|slot| inhabited.contains(&slot.type_()))
                })
                .map(|case| case.source())
                .collect()
        })
        .collect()
}

/// Forms one construction equation without trusting published enum subsets.
fn inhabitation_rule_for_planned_type(
    program: &GenericLIRProgram,
    terms: &[CanonicalSpecializationTerm],
    enums: &[PlannedEnumInstance],
    structs: &[PlannedStructInstance],
    type_: CanonicalSpecializationTermID,
) -> PlannedTypeInhabitationRule {
    let term = terms
        .get(type_.index)
        .filter(|term| term.id() == type_)
        .expect("an inhabitation equation names one exact plan-owned term");
    let enum_source = match term.kind() {
        CanonicalSpecializationTermKind::Concrete(
            CanonicalSpecializationValue::NominalEnumType(source),
        ) => Some(*source),
        CanonicalSpecializationTermKind::Specialization { declaration, .. } => {
            enum_source_for_generic_declaration(program, *declaration)
        }
        _ => None,
    };
    if let Some(source) = enum_source {
        let key = PlannedEnumSpecializationKey { source, type_ };
        let Some(instance) = enums.iter().find(|instance| instance.key == key) else {
            return PlannedTypeInhabitationRule::ImmediatePossibility;
        };
        let source_upper_bound = program
            .enum_definition(source)
            .expect("a planned enum equation retains its Generic-LIR source")
            .runtime_possible_cases();
        return PlannedTypeInhabitationRule::Sum(
            instance
                .cases()
                .iter()
                .filter(|case| source_upper_bound.contains(&case.source()))
                .map(|case| case.payload().iter().map(|slot| slot.type_()).collect())
                .collect(),
        );
    }

    let struct_source = match term.kind() {
        CanonicalSpecializationTermKind::Concrete(
            CanonicalSpecializationValue::NominalStructType(source),
        ) => Some(*source),
        CanonicalSpecializationTermKind::Specialization { declaration, .. } => {
            struct_source_for_generic_declaration(program, *declaration)
        }
        _ => None,
    };
    if let Some(source) = struct_source {
        let key = PlannedStructSpecializationKey { source, type_ };
        let Some(instance) = structs.iter().find(|instance| instance.key == key) else {
            return PlannedTypeInhabitationRule::ImmediatePossibility;
        };
        return PlannedTypeInhabitationRule::Product(
            instance
                .fields()
                .iter()
                .map(|field| field.type_())
                .collect(),
        );
    }

    match term.kind() {
        CanonicalSpecializationTermKind::TupleType { elements } => {
            PlannedTypeInhabitationRule::Product(elements.clone())
        }
        CanonicalSpecializationTermKind::ArrayType { count, element } => {
            let count = terms
                .get(count.index)
                .filter(|term| term.id() == *count)
                .expect("a planned Array count belongs to its plan");
            match count.kind() {
                CanonicalSpecializationTermKind::Concrete(
                    CanonicalSpecializationValue::SignedInteger { value: 0, .. },
                ) => PlannedTypeInhabitationRule::Product(Vec::new()),
                CanonicalSpecializationTermKind::Concrete(
                    CanonicalSpecializationValue::SignedInteger { .. },
                ) => PlannedTypeInhabitationRule::Product(vec![*element]),
                _ => PlannedTypeInhabitationRule::ImmediatePossibility,
            }
        }
        _ => PlannedTypeInhabitationRule::ImmediatePossibility,
    }
}

struct Planner<'program> {
    program: &'program GenericLIRProgram,
    id: MonomorphizationPlanID,
    empty_environment: CanonicalSpecializationEnvironmentID,
    roots: Vec<PlannedFunctionInstanceID>,
    instances: Vec<PlannedFunctionInstance>,
    edges: Vec<Vec<PlanningEdge>>,
    keys: HashMap<MonomorphicSpecializationKey, PlannedFunctionInstanceID>,
    foreign_functions: Vec<PlannedForeignFunction>,
    foreign_function_keys:
        HashMap<GenericLIRForeignFunctionDeclarationID, PlannedForeignFunctionID>,
    compiler_operations: Vec<PlannedCompilerOperation>,
    compiler_operation_keys:
        HashMap<GenericLIRCompilerOperationDeclarationID, PlannedCompilerOperationID>,
    foreign_symbol_contracts: Vec<PlannedForeignSymbolContract>,
    foreign_symbol_keys: HashMap<Vec<u8>, PlannedForeignSymbolContractID>,
    external_callables: Vec<PlannedExternalCallable>,
    enums: Vec<PlannedEnumInstance>,
    enum_keys: HashMap<PlannedEnumSpecializationKey, PlannedEnumInstanceID>,
    structs: Vec<PlannedStructInstance>,
    struct_keys: HashMap<PlannedStructSpecializationKey, PlannedStructInstanceID>,
    structural_types: Vec<CanonicalSpecializationTermID>,
    structural_type_set: HashSet<CanonicalSpecializationTermID>,
    runtime_layout_structural_types: HashSet<CanonicalSpecializationTermID>,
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
            foreign_functions: Vec::new(),
            foreign_function_keys: HashMap::new(),
            compiler_operations: Vec::new(),
            compiler_operation_keys: HashMap::new(),
            foreign_symbol_contracts: Vec::new(),
            foreign_symbol_keys: HashMap::new(),
            external_callables: Vec::new(),
            enums: Vec::new(),
            enum_keys: HashMap::new(),
            structs: Vec::new(),
            struct_keys: HashMap::new(),
            structural_types: Vec::new(),
            structural_type_set: HashSet::new(),
            runtime_layout_structural_types: HashSet::new(),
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

        // Specialize control flow before letting a body contribute any graph
        // edges. Each newly reserved callable repeats that ordering for its
        // own closed environment, so a dead arm cannot reserve another
        // function, external symbol, or runtime definition.
        let mut next = 0;
        while next < self.instances.len() {
            let instance = PlannedFunctionInstanceID::new(self.id, next);
            self.close_instance_runtime(instance)?;
            self.discover_instance_reachability(instance)?;
            next += 1;
        }

        // Runtime closure descends eagerly from each callable type through
        // every struct field and runtime-possible enum payload. Complete
        // payload metadata may additionally reserve structs reachable only
        // through impossible cases; those definitions close separately and
        // intentionally do not become runtime-layout roots here.

        let plan = MonomorphizationPlan {
            id: self.id,
            target_description: self.program.target_description(),
            empty_environment: self.empty_environment,
            roots: self.roots,
            instances: self.instances,
            foreign_functions: self.foreign_functions,
            compiler_operations: self.compiler_operations,
            foreign_symbol_contracts: self.foreign_symbol_contracts,
            external_callables: self.external_callables,
            enums: self.enums,
            structs: self.structs,
            structural_types: self.structural_types,
            runtime_layout_structural_types: self.runtime_layout_structural_types,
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

    /// Interns one reachable foreign declaration without inventing a body.
    ///
    /// The declaration's logical signature is already closed by semantic and
    /// generic-LIR validation. Re-closing its terms here gives every later
    /// phase plan-owned type identities, while the exact source declaration
    /// remains the authority for names, labels, effects, and source evidence.
    fn reserve_foreign_function(
        &mut self,
        source: GenericLIRForeignFunctionDeclarationID,
        origin: PlannedExternalCallableOrigin,
    ) -> Result<PlannedForeignFunctionID, MonomorphizationPlanningError> {
        if let Some(existing) = self.foreign_function_keys.get(&source) {
            return Ok(*existing);
        }

        let foreign = self
            .program
            .foreign_function_declaration(source)
            .expect("a reachable foreign call names generic-LIR metadata");
        let parameter_sources = foreign
            .parameters()
            .iter()
            .map(|parameter| (parameter.type_(), Some(parameter.type_span())))
            .collect::<Vec<_>>();
        let return_source = foreign.signature().result_type().term();
        let signature_span = Some(foreign.signature_span());
        let symbol_contract = foreign.linkage().symbol_contract().clone();
        let display_name = self
            .program
            .declaration(foreign.declaration())
            .and_then(|declaration| self.program.binding(declaration.binding()))
            .and_then(|binding| binding.name().text())
            .expect("a foreign declaration has a source-facing binding name")
            .to_owned();
        let context = ClosingContext::default();
        let parameter_types = parameter_sources
            .into_iter()
            .map(|(type_, span)| match type_ {
                crate::GenericLIRForeignParameterType::Value(type_) => self
                    .close_runtime_type(type_.term(), &context, span)
                    .map(PlannedForeignParameterType::Value),
                crate::GenericLIRForeignParameterType::ByteRegion(kind) => {
                    Ok(PlannedForeignParameterType::ByteRegion(kind))
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        let return_type = self.close_runtime_type(return_source, &context, signature_span)?;

        let id = PlannedForeignFunctionID::new(self.id, self.foreign_functions.len());
        let symbol_contract = self.reserve_foreign_symbol_contract(symbol_contract, id);
        self.foreign_functions.push(PlannedForeignFunction {
            id,
            source,
            display_name,
            origin,
            parameter_types,
            return_type,
            symbol_contract,
        });
        assert!(self.foreign_function_keys.insert(source, id).is_none());
        self.external_callables
            .push(PlannedExternalCallable::ForeignFunction(id));
        Ok(id)
    }

    /// Interns one reachable authenticated compiler operation without a body.
    fn reserve_compiler_operation(
        &mut self,
        source: GenericLIRCompilerOperationDeclarationID,
        origin: PlannedExternalCallableOrigin,
    ) -> Result<PlannedCompilerOperationID, MonomorphizationPlanningError> {
        if let Some(existing) = self.compiler_operation_keys.get(&source) {
            return Ok(*existing);
        }

        let operation = self
            .program
            .compiler_operation_declaration(source)
            .expect("a reachable compiler-operation call names authenticated generic-LIR metadata");
        let parameter_sources = operation
            .parameters()
            .iter()
            .map(|parameter| parameter.type_().term())
            .collect::<Vec<_>>();
        let return_source = operation.result_type().term();
        let signature_span = Some(operation.signature_span());
        let context = ClosingContext::default();
        let parameter_types = parameter_sources
            .into_iter()
            .map(|type_| self.close_runtime_type(type_, &context, signature_span))
            .collect::<Result<Vec<_>, _>>()?;
        let return_type = self.close_runtime_type(return_source, &context, signature_span)?;

        let id = PlannedCompilerOperationID::new(self.id, self.compiler_operations.len());
        self.compiler_operations.push(PlannedCompilerOperation {
            id,
            source,
            origin,
            parameter_types,
            return_type,
            scalar_outcome: operation.scalar_outcome(),
            scalar_range: operation.scalar_range(),
        });
        assert!(self.compiler_operation_keys.insert(source, id).is_none());
        self.external_callables
            .push(PlannedExternalCallable::CompilerOperation(id));
        Ok(id)
    }

    /// Canonicalizes the link-unit contract while preserving declaration identity.
    fn reserve_foreign_symbol_contract(
        &mut self,
        contract: LIRForeignSymbolContract,
        first_declaration: PlannedForeignFunctionID,
    ) -> PlannedForeignSymbolContractID {
        let symbol = contract.symbol().as_bytes().to_vec();
        if let Some(existing) = self.foreign_symbol_keys.get(symbol.as_slice()) {
            let existing_contract = &self.foreign_symbol_contracts[existing.index].contract;
            assert_eq!(
                existing_contract, &contract,
                "equal exact foreign symbols retain one compatible checked contract"
            );
            return *existing;
        }

        let id = PlannedForeignSymbolContractID::new(self.id, self.foreign_symbol_contracts.len());
        self.foreign_symbol_contracts
            .push(PlannedForeignSymbolContract {
                id,
                contract,
                first_declaration,
            });
        assert!(self.foreign_symbol_keys.insert(symbol, id).is_none());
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
        self.close_runtime_type_reachability(closed, span, &mut Vec::new())?;
        Ok(closed)
    }

    /// Closes definitions and containment reachable through one runtime type.
    ///
    /// Canonical closure is also used for compile-time specialization facts,
    /// where a tuple-shaped term must not make runtime definitions reachable.
    /// This separate traversal applies only at runtime type sites and follows
    /// structural tuple elements until it reaches nominal leaves. It is also
    /// the source-anchored capability gate for target-resolved Lace `Int` and
    /// the Lace-`Int` count inside `Core.String`, so no signature, tuple, or
    /// aggregate can defer a missing-layout failure to sealing.
    fn close_runtime_type_reachability(
        &mut self,
        closed: CanonicalSpecializationTermID,
        span: Option<Span>,
        lineage: &mut Vec<AggregateTemplate>,
    ) -> Result<(), MonomorphizationPlanningError> {
        let lace_int_layout = self.selected_lace_int_layout();
        self.close_runtime_type_reachability_with_lace_int_layout(
            closed,
            span,
            lineage,
            lace_int_layout,
        )
    }

    /// Applies runtime reachability under one retained Lace `Int` capability.
    ///
    /// The ordinary entry point supplies the selected target's immutable
    /// evidence for direct `Int` values and String descriptor counts. Keeping
    /// the option explicit through structural recursion lets absent-capability
    /// contracts exercise nested runtime types without manufacturing a
    /// [`TargetDescription`] that `lace-target` did not authenticate.
    fn close_runtime_type_reachability_with_lace_int_layout(
        &mut self,
        closed: CanonicalSpecializationTermID,
        span: Option<Span>,
        lineage: &mut Vec<AggregateTemplate>,
        lace_int_layout: Option<LaceIntegerLayout>,
    ) -> Result<(), MonomorphizationPlanningError> {
        self.require_runtime_type_target_capability(closed, lace_int_layout, span)?;
        if let Some(enumeration) = self.enum_source_for_closed_type(closed) {
            let instance = self.reserve_enum_instance(enumeration, closed);
            return self.close_enum_instance(instance, span, lineage);
        }
        if let Some(structure) = self.struct_source_for_closed_type(closed) {
            if lineage.contains(&AggregateTemplate::Struct(structure)) {
                return Err(self.recursive_aggregate_containment_diagnostic(span));
            }
            let instance = self.reserve_struct_instance(structure, closed);
            return self.close_struct_instance(instance, lineage);
        }
        let kind = self.terms[closed.index].kind.clone();
        match kind {
            CanonicalSpecializationTermKind::TupleType { elements } => {
                for element in elements {
                    self.close_runtime_type_reachability_with_lace_int_layout(
                        element,
                        span,
                        lineage,
                        lace_int_layout,
                    )?;
                }
                self.register_structural_type(closed, true);
            }
            CanonicalSpecializationTermKind::ArrayType { count, element } => {
                let count = self.require_nonnegative_array_count(count, span)?;
                // Logical T is retained even for an empty product. Metadata
                // closure names it without claiming a physical dependency.
                self.reserve_payload_type_identities(element, span)?;
                if count > 0 {
                    self.close_runtime_type_reachability_with_lace_int_layout(
                        element,
                        span,
                        lineage,
                        lace_int_layout,
                    )?;
                }
                self.register_structural_type(closed, true);
            }
            _ => {}
        }
        Ok(())
    }

    /// Registers one tuple/Array after all structural descriptor children.
    fn register_structural_type(
        &mut self,
        closed: CanonicalSpecializationTermID,
        requires_runtime_layout: bool,
    ) {
        if self.structural_type_set.insert(closed) {
            self.structural_types.push(closed);
        }
        if requires_runtime_layout {
            self.runtime_layout_structural_types.insert(closed);
        }
    }

    /// Extracts one specialization-closed nonnegative target-`Int` count.
    fn require_nonnegative_array_count(
        &self,
        count: CanonicalSpecializationTermID,
        span: Option<Span>,
    ) -> Result<i128, MonomorphizationPlanningError> {
        let Some(CanonicalSpecializationTerm {
            kind:
                CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::SignedInteger {
                    value,
                    ..
                }),
            ..
        }) = self
            .terms
            .get(count.index)
            .filter(|term| term.id() == count)
        else {
            return Err(self.diagnostic(
                "native specialization requires a concrete fixed-array count",
                span,
                "this reachable Array count did not reduce to one concrete Int value",
            ));
        };
        if value < &0 {
            return Err(self.diagnostic(
                "fixed-array count must be nonnegative",
                span,
                "this reachable Array specialization has a negative element count",
            ));
        }
        Ok(*value)
    }

    /// Closes one reachable Array index check and eliminates deferred evidence.
    ///
    /// Semantic checking can prove a concrete index, require a runtime
    /// guard, or defer either the count or normalized index while a generic
    /// binder remains rigid. This is the unique refinement point: both terms
    /// are now closed under the selected instance, necessarily invalid
    /// specializations are diagnosed at the source index, and every surviving
    /// operation receives one of the two executable bounds states.
    fn close_array_index_check(
        &mut self,
        source_array_type: GenericLIRType,
        source_normalized_index: Option<GenericLIRCompileTimeTermID>,
        source_evidence: GenericLIRArrayBoundsEvidence,
        context: &ClosingContext,
        index_span: Span,
    ) -> Result<PlannedArrayIndexCheck, MonomorphizationPlanningError> {
        let array_type =
            self.close_runtime_type(source_array_type.term(), context, Some(index_span))?;
        let CanonicalSpecializationTermKind::ArrayType {
            count: count_term, ..
        } = &self
            .terms
            .get(array_type.index)
            .filter(|term| term.id() == array_type)
            .expect("a closed Array index-check type belongs to its plan")
            .kind
        else {
            panic!("generic-LIR validation proves an Array index check has structural Array type")
        };
        let count = self.require_nonnegative_array_count(*count_term, Some(index_span))?;

        let normalized_index = source_normalized_index
            .map(|index| self.close_term(index, context, Some(index_span)))
            .transpose()?
            .map(|index| {
                let CanonicalSpecializationTermKind::Concrete(
                    CanonicalSpecializationValue::SignedInteger { value, .. },
                ) = &self
                    .terms
                    .get(index.index)
                    .filter(|term| term.id() == index)
                    .expect("a closed normalized Array index belongs to its plan")
                    .kind
                else {
                    return Err(self.diagnostic(
                        "native specialization requires a concrete fixed-array index",
                        Some(index_span),
                        "this reachable normalized index did not reduce to one concrete Int value",
                    ));
                };
                Ok(*value)
            })
            .transpose()?;

        if count == 0 {
            return Err(self.diagnostic(
                "cannot index an empty Array",
                Some(index_span),
                "this Array has no elements",
            ));
        }

        let bounds_evidence = if let Some(index) = normalized_index {
            if index < 0 || index >= count {
                let message = format!("array index {index} is out of range for {count} elements");
                let label = format!("valid indices are 0 through {}", count - 1);
                return Err(self.diagnostic(&message, Some(index_span), &label));
            }
            PlannedArrayBoundsEvidence::KnownInBounds { index }
        } else {
            PlannedArrayBoundsEvidence::RuntimeGuardRequired
        };

        match source_evidence {
            GenericLIRArrayBoundsEvidence::KnownInBounds => assert!(
                matches!(
                    bounds_evidence,
                    PlannedArrayBoundsEvidence::KnownInBounds { .. }
                ),
                "semantic KnownInBounds evidence closes to the same concrete proof",
            ),
            GenericLIRArrayBoundsEvidence::RuntimeGuardRequired => assert_eq!(
                bounds_evidence,
                PlannedArrayBoundsEvidence::RuntimeGuardRequired,
                "semantic runtime-guard evidence remains dynamic after specialization",
            ),
            GenericLIRArrayBoundsEvidence::DeferredToSpecialization => {}
        }

        Ok(PlannedArrayIndexCheck {
            array_type,
            bounds_evidence,
        })
    }

    /// Closes a byte-region check and eliminates its deferred bounds state.
    fn close_foreign_byte_region_check(
        &mut self,
        source_type: GenericLIRType,
        source_evidence: GenericLIRForeignByteRegionBoundsEvidence,
        context: &ClosingContext,
        span: Option<Span>,
    ) -> Result<PlannedForeignByteRegionCheck, MonomorphizationPlanningError> {
        let source_type = self.close_runtime_type(source_type.term(), context, span)?;
        if matches!(
            self.terms
                .get(source_type.index)
                .filter(|term| term.id() == source_type)
                .expect("a closed foreign byte-region type belongs to its plan")
                .kind,
            CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::CoreStringType)
        ) {
            let bounds_evidence = match source_evidence {
                GenericLIRForeignByteRegionBoundsEvidence::KnownInBounds { start, count } => {
                    PlannedForeignByteRegionBoundsEvidence::KnownInBounds { start, count }
                }
                GenericLIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired => {
                    PlannedForeignByteRegionBoundsEvidence::RuntimeGuardRequired
                }
                GenericLIRForeignByteRegionBoundsEvidence::DeferredToSpecialization { .. } => {
                    panic!("generic validation forbids deferred String-region extent")
                }
            };
            return Ok(PlannedForeignByteRegionCheck {
                source_type,
                bounds_evidence,
            });
        }
        let CanonicalSpecializationTermKind::ArrayType {
            count: count_term, ..
        } = &self
            .terms
            .get(source_type.index)
            .filter(|term| term.id() == source_type)
            .expect("a closed foreign byte-region type belongs to its plan")
            .kind
        else {
            panic!("generic-LIR validation proves a byte region uses structural Array")
        };
        let available = self.require_nonnegative_array_count(*count_term, span)?;
        let (known_start, known_count) = match source_evidence {
            GenericLIRForeignByteRegionBoundsEvidence::KnownInBounds { start, count } => {
                (Some(start), Some(count))
            }
            GenericLIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired => (None, None),
            GenericLIRForeignByteRegionBoundsEvidence::DeferredToSpecialization {
                start,
                count,
            } => (start, count),
        };

        // A single retained literal can already make every runtime execution
        // invalid after N closes. Validate each fact independently before
        // asking whether the pair is complete; otherwise `start > N` with a
        // dynamic count (or `count > N` with a dynamic start) would be
        // incorrectly weakened to a runtime guard.
        let known_start_is_invalid =
            known_start.is_some_and(|start| start < 0 || start > available);
        let known_count_is_invalid =
            known_count.is_some_and(|count| count < 0 || count > available);
        let known_pair_is_invalid = match (known_start, known_count) {
            (Some(start), Some(count)) if start >= 0 && start <= available && count >= 0 => {
                count > available - start
            }
            _ => false,
        };
        if known_start_is_invalid || known_count_is_invalid || known_pair_is_invalid {
            let start = known_start
                .map(|value| value.to_string())
                .unwrap_or_else(|| "runtime".to_owned());
            let count = known_count
                .map(|value| value.to_string())
                .unwrap_or_else(|| "runtime".to_owned());
            return Err(self.diagnostic(
                "foreign byte-region bounds are out of range after specialization",
                span,
                &format!(
                    "required `0 <= start <= start + count <= {available}`, found start {start} and count {count}"
                ),
            ));
        }

        let bounds_evidence = if let (Some(start), Some(count)) = (known_start, known_count) {
            PlannedForeignByteRegionBoundsEvidence::KnownInBounds { start, count }
        } else {
            PlannedForeignByteRegionBoundsEvidence::RuntimeGuardRequired
        };
        if matches!(
            source_evidence,
            GenericLIRForeignByteRegionBoundsEvidence::KnownInBounds { .. }
        ) {
            assert!(matches!(
                bounds_evidence,
                PlannedForeignByteRegionBoundsEvidence::KnownInBounds { .. }
            ));
        }
        if matches!(
            source_evidence,
            GenericLIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired
        ) {
            assert_eq!(
                bounds_evidence,
                PlannedForeignByteRegionBoundsEvidence::RuntimeGuardRequired,
            );
        }
        Ok(PlannedForeignByteRegionCheck {
            source_type,
            bounds_evidence,
        })
    }

    fn reserve_enum_instance(
        &mut self,
        source: GenericLIREnumID,
        type_: CanonicalSpecializationTermID,
    ) -> PlannedEnumInstanceID {
        let key = PlannedEnumSpecializationKey { source, type_ };
        if let Some(existing) = self.enum_keys.get(&key) {
            return *existing;
        }
        self.program
            .enum_definition(source)
            .expect("a reachable enum type names a local generic-LIR definition");
        let id = PlannedEnumInstanceID::new(self.id, self.enums.len());
        self.enums.push(PlannedEnumInstance {
            id,
            key,
            cases: None,
            runtime_possible_cases: Vec::new(),
            metadata_identity_closure_complete: false,
            runtime_reachability_closed: false,
        });
        self.enum_keys.insert(key, id);
        id
    }

    /// Reconstructs the telescope context encoded by one planned enum key.
    ///
    /// The key's canonical type is the authority for the application. Matching
    /// each source binder to that type's closed argument closes rigid payload
    /// slots without consulting construction order, surviving-case order, or
    /// any other occurrence-specific vector.
    fn enum_closing_context(
        &self,
        key: PlannedEnumSpecializationKey,
        span: Option<Span>,
    ) -> Result<ClosingContext, MonomorphizationPlanningError> {
        match &self.terms[key.type_.index].kind {
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::NominalEnumType(source),
            ) => {
                assert_eq!(
                    *source, key.source,
                    "a direct planned key names its exact source enum",
                );
                Ok(ClosingContext::default())
            }
            CanonicalSpecializationTermKind::Specialization {
                declaration,
                environment,
                arguments,
            } => {
                assert_eq!(
                    enum_source_for_generic_declaration(self.program, *declaration),
                    Some(key.source),
                    "a generic planned key applies the wrapper of its exact source enum",
                );
                let declaration = self
                    .program
                    .declaration(*declaration)
                    .expect("a closed enum application retains its Generic declaration");
                let GenericLIRDeclarationKind::Generic(generic_id) = declaration.kind() else {
                    unreachable!("the source-chain proof established a Generic declaration")
                };
                let generic = self
                    .program
                    .generic(generic_id)
                    .expect("a closed enum application retains its source telescope");
                if !generic.requirements().is_empty() {
                    return Err(self.diagnostic(
                        "native specialization cannot close a constrained generic enum",
                        span,
                        "this enum application requires conformance evidence outside the current native subset",
                    ));
                }
                assert_eq!(
                    arguments.len(),
                    generic.binders().len(),
                    "a closed enum application supplies one argument per source binder",
                );
                let mut context = self.context_for_environment(*environment);
                context.binders.extend(
                    generic
                        .binders()
                        .iter()
                        .copied()
                        .zip(arguments.iter().copied()),
                );
                Ok(context)
            }
            _ => panic!("a planned enum key is a direct or specialized enum type"),
        }
    }

    /// Closes source payload types before following runtime containment.
    ///
    /// Complete cases are metadata even when a case is impossible. Their
    /// payload types must therefore close and reserve the identities needed by
    /// monomorphic LIR, while only `runtime_possible_cases` contribute storage
    /// edges. Publishing the complete case vector before reserving nested type
    /// identities breaks recursive metadata graphs without weakening the later
    /// runtime-cycle proof.
    fn close_enum_definition(
        &mut self,
        id: PlannedEnumInstanceID,
        span: Option<Span>,
    ) -> Result<(), MonomorphizationPlanningError> {
        if self.enums[id.index].cases.as_ref().is_some() {
            return Ok(());
        }
        let source = self.enums[id.index].key.source;
        let source_cases = self
            .program
            .enum_definition(source)
            .expect("a planned enum retains its generic-LIR definition")
            .cases()
            .iter()
            .map(|case| {
                (
                    case.id(),
                    case.payload()
                        .iter()
                        .map(|slot| {
                            (
                                slot.id(),
                                slot.declared_type().term(),
                                Some(slot.type_expression_span()),
                            )
                        })
                        .collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>();

        let context = self.enum_closing_context(
            self.enums[id.index].key,
            span.or(Some(
                self.program
                    .enum_definition(source)
                    .expect("a planned enum retains its source definition")
                    .name_span(),
            )),
        )?;
        let mut cases = Vec::with_capacity(source_cases.len());
        for (source, payload) in source_cases {
            let mut closed_payload = Vec::with_capacity(payload.len());
            for (source, type_, type_span) in payload {
                let type_ = self.close_term(type_, &context, type_span.or(span))?;
                closed_payload.push(PlannedEnumPayloadSlotClosure { source, type_ });
            }
            cases.push(PlannedEnumCaseClosure {
                source,
                payload: closed_payload,
            });
        }
        assert!(self.enums[id.index].cases.replace(cases).is_none());

        Ok(())
    }

    /// Reserves definitions required to name a complete source payload type.
    ///
    /// This traversal does not assert storage reachability. In particular, a
    /// nominal mentioned only by an impossible case remains representable
    /// metadata without making that case participate in finite-layout cycles.
    fn reserve_payload_type_identities(
        &mut self,
        closed: CanonicalSpecializationTermID,
        span: Option<Span>,
    ) -> Result<(), MonomorphizationPlanningError> {
        self.reserve_payload_type_identities_with_lineage(closed, span, &mut Vec::new())
    }

    /// Closes the finite definition graph needed to name one payload type.
    ///
    /// Revisiting the same exact instance closes an ordinary recursive metadata
    /// graph. Revisiting one source template through a distinct application is
    /// instead an expanding graph with no finite set of closed definitions.
    fn reserve_payload_type_identities_with_lineage(
        &mut self,
        closed: CanonicalSpecializationTermID,
        span: Option<Span>,
        lineage: &mut Vec<(AggregateTemplate, MetadataAggregateInstance)>,
    ) -> Result<(), MonomorphizationPlanningError> {
        if let Some(enumeration) = self.enum_source_for_closed_type(closed) {
            let instance = self.reserve_enum_instance(enumeration, closed);
            if self.enums[instance.index].metadata_identity_closure_complete {
                return Ok(());
            }
            let template = AggregateTemplate::Enum(enumeration);
            let exact = MetadataAggregateInstance::Enum(instance);
            if let Some((_, active)) = lineage
                .iter()
                .find(|(active_template, _)| *active_template == template)
            {
                return if *active == exact {
                    Ok(())
                } else {
                    Err(self.recursive_aggregate_metadata_diagnostic(span))
                };
            }
            lineage.push((template, exact));
            self.close_enum_definition(instance, span)?;
            let payload_types = self.enums[instance.index]
                .cases()
                .iter()
                .flat_map(PlannedEnumCaseClosure::payload)
                .map(|slot| {
                    let source = self
                        .program
                        .enum_payload_slot(slot.source())
                        .expect("planned payload metadata retains its source slot");
                    (slot.type_(), Some(source.type_expression_span()))
                })
                .collect::<Vec<_>>();
            for (type_, type_span) in payload_types {
                if let Err(error) = self.reserve_payload_type_identities_with_lineage(
                    type_,
                    type_span.or(span),
                    lineage,
                ) {
                    assert_eq!(lineage.pop(), Some((template, exact)));
                    return Err(error);
                }
            }
            assert_eq!(lineage.pop(), Some((template, exact)));
            self.enums[instance.index].metadata_identity_closure_complete = true;
            return Ok(());
        }
        if let Some(structure) = self.struct_source_for_closed_type(closed) {
            let instance = self.reserve_struct_instance(structure, closed);
            if self.structs[instance.index].metadata_identity_closure_complete {
                return Ok(());
            }
            let template = AggregateTemplate::Struct(structure);
            let exact = MetadataAggregateInstance::Struct(instance);
            if let Some((_, active)) = lineage
                .iter()
                .find(|(active_template, _)| *active_template == template)
            {
                return if *active == exact {
                    Ok(())
                } else {
                    Err(self.recursive_aggregate_metadata_diagnostic(span))
                };
            }
            lineage.push((template, exact));
            self.close_struct_definition(instance, span)?;
            let source = self
                .program
                .struct_definition(structure)
                .expect("planned struct metadata retains its source definition");
            let field_types = self.structs[instance.index]
                .fields()
                .iter()
                .zip(source.fields())
                .map(|(field, source)| (field.type_(), Some(source.annotation_span())))
                .collect::<Vec<_>>();
            for (type_, type_span) in field_types {
                if let Err(error) = self.reserve_payload_type_identities_with_lineage(
                    type_,
                    type_span.or(span),
                    lineage,
                ) {
                    assert_eq!(lineage.pop(), Some((template, exact)));
                    return Err(error);
                }
            }
            assert_eq!(lineage.pop(), Some((template, exact)));
            self.structs[instance.index].metadata_identity_closure_complete = true;
            return Ok(());
        }
        let kind = self.terms[closed.index].kind.clone();
        match kind {
            CanonicalSpecializationTermKind::TupleType { elements } => {
                for element in elements {
                    self.reserve_payload_type_identities_with_lineage(element, span, lineage)?;
                }
                self.register_structural_type(closed, false);
            }
            CanonicalSpecializationTermKind::ArrayType { count, element } => {
                self.require_nonnegative_array_count(count, span)?;
                self.reserve_payload_type_identities_with_lineage(element, span, lineage)?;
                self.register_structural_type(closed, false);
            }
            _ => {}
        }
        Ok(())
    }

    /// Refines every reserved enum application by one shared least fixed point.
    ///
    /// Complete metadata closure runs first, so each nominal dependency is a
    /// finite plan-owned node. The fixed point then starts with no inhabited
    /// types and admits only types whose construction equation is satisfied.
    /// This makes exact recursive cycles impossible without a base, while an
    /// empty product remains an immediate construction. The published
    /// Generic-LIR inventory remains an upper bound, so conservative planner
    /// leaves cannot reintroduce a case already disproved upstream.
    /// Recomputing all reserved applications together prevents the answer from
    /// depending on which function or payload happened to reserve an instance
    /// first.
    fn refine_runtime_possible_enum_cases(&mut self) {
        let expected = expected_runtime_possible_enum_cases(
            self.program,
            &self.terms,
            &self.enums,
            &self.structs,
        );
        assert_eq!(
            expected.len(),
            self.enums.len(),
            "inhabitation refinement covers every reserved enum application",
        );
        for (enumeration, possible) in self.enums.iter_mut().zip(expected) {
            enumeration.runtime_possible_cases = possible;
        }
    }

    /// Follows only payloads that can occur in a runtime enum value.
    fn close_enum_instance(
        &mut self,
        id: PlannedEnumInstanceID,
        span: Option<Span>,
        lineage: &mut Vec<AggregateTemplate>,
    ) -> Result<(), MonomorphizationPlanningError> {
        self.close_enum_definition(id, span)?;
        self.reserve_payload_type_identities(self.enums[id.index].key.type_, span)?;
        self.refine_runtime_possible_enum_cases();
        if self.enums[id.index].runtime_reachability_closed {
            return Ok(());
        }
        let source = self.enums[id.index].key.source;
        let template = AggregateTemplate::Enum(source);
        if lineage.contains(&template) {
            return Err(self.recursive_aggregate_containment_diagnostic(span));
        }
        lineage.push(template);

        let runtime_cases = self.enums[id.index].runtime_possible_cases.clone();
        let runtime_payload_types = runtime_cases
            .iter()
            .flat_map(|case| {
                self.enums[id.index]
                    .cases()
                    .iter()
                    .find(|closed| closed.source() == *case)
                    .expect("runtime cases belong to the complete closed inventory")
                    .payload()
            })
            .map(|slot| {
                let source = self
                    .program
                    .enum_payload_slot(slot.source())
                    .expect("runtime payload closure retains its exact source slot");
                (slot.type_(), Some(source.type_expression_span()))
            })
            .collect::<Vec<_>>();
        for (type_, payload_span) in runtime_payload_types {
            if let Err(error) =
                self.close_runtime_type_reachability(type_, payload_span.or(span), lineage)
            {
                assert_eq!(lineage.pop(), Some(template));
                return Err(error);
            }
        }
        assert_eq!(lineage.pop(), Some(template));
        self.enums[id.index].runtime_reachability_closed = true;
        Ok(())
    }

    fn enum_source_for_closed_type(
        &self,
        type_: CanonicalSpecializationTermID,
    ) -> Option<GenericLIREnumID> {
        match &self.terms[type_.index].kind {
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::NominalEnumType(enumeration),
            ) => Some(*enumeration),
            CanonicalSpecializationTermKind::Specialization { declaration, .. } => {
                enum_source_for_generic_declaration(self.program, *declaration)
            }
            _ => None,
        }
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
            metadata_identity_closure_complete: false,
            runtime_reachability_closed: false,
        });
        self.struct_keys.insert(key, id);
        id
    }

    /// Returns the nominal source denoted by one closed runtime type.
    ///
    /// A direct non-generic nominal remains a concrete value. A generic
    /// nominal is deliberately still a structural `Specialization`: flattening
    /// it would lose the application arguments needed for field closure and
    /// would collapse distinct instances of the same source template.
    fn struct_source_for_closed_type(
        &self,
        type_: CanonicalSpecializationTermID,
    ) -> Option<GenericLIRStructID> {
        match &self.terms[type_.index].kind {
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::NominalStructType(structure),
            ) => Some(*structure),
            CanonicalSpecializationTermKind::Specialization { declaration, .. } => {
                struct_source_for_generic_declaration(self.program, *declaration)
            }
            _ => None,
        }
    }

    /// Reconstructs the telescope context encoded by one planned nominal key.
    fn struct_closing_context(
        &self,
        key: PlannedStructSpecializationKey,
        span: Option<Span>,
    ) -> Result<ClosingContext, MonomorphizationPlanningError> {
        match &self.terms[key.type_.index].kind {
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::NominalStructType(source),
            ) => {
                assert_eq!(
                    *source, key.source,
                    "a direct planned key names its exact source struct",
                );
                Ok(ClosingContext::default())
            }
            CanonicalSpecializationTermKind::Specialization {
                declaration,
                environment,
                arguments,
            } => {
                assert_eq!(
                    struct_source_for_generic_declaration(self.program, *declaration),
                    Some(key.source),
                    "a generic planned key applies the wrapper of its exact source struct",
                );
                let declaration = self
                    .program
                    .declaration(*declaration)
                    .expect("a closed nominal application retains its Generic declaration");
                let GenericLIRDeclarationKind::Generic(generic_id) = declaration.kind() else {
                    unreachable!("the source-chain proof established a Generic declaration")
                };
                let generic = self
                    .program
                    .generic(generic_id)
                    .expect("a closed nominal application retains its source telescope");
                if !generic.requirements().is_empty() {
                    return Err(self.diagnostic(
                        "native specialization cannot close a constrained generic struct",
                        span,
                        "this struct application requires conformance evidence outside the current native subset",
                    ));
                }
                assert_eq!(
                    arguments.len(),
                    generic.binders().len(),
                    "a closed nominal application supplies one argument per struct binder",
                );
                let mut context = self.context_for_environment(*environment);
                context.binders.extend(
                    generic
                        .binders()
                        .iter()
                        .copied()
                        .zip(arguments.iter().copied()),
                );
                Ok(context)
            }
            _ => panic!("a planned nominal key is a direct or specialized struct type"),
        }
    }

    /// Follows the by-value runtime shape of one closed stored-field type.
    fn close_struct_field_reachability(
        &mut self,
        closed: CanonicalSpecializationTermID,
        span: Option<Span>,
        lineage: &mut Vec<AggregateTemplate>,
    ) -> Result<(), MonomorphizationPlanningError> {
        let lace_int_layout = self.selected_lace_int_layout();
        self.require_runtime_type_target_capability(closed, lace_int_layout, span)?;
        if let Some(source) = self.enum_source_for_closed_type(closed) {
            let instance = self.reserve_enum_instance(source, closed);
            return self.close_enum_instance(instance, span, lineage);
        }
        if let Some(source) = self.struct_source_for_closed_type(closed) {
            if lineage.contains(&AggregateTemplate::Struct(source)) {
                return Err(self.recursive_aggregate_containment_diagnostic(span));
            }
            let child = self.reserve_struct_instance(source, closed);
            return self.close_struct_instance(child, lineage);
        }

        let kind = self.terms[closed.index].kind.clone();
        match kind {
            CanonicalSpecializationTermKind::TupleType { elements } => {
                for element in elements {
                    self.close_struct_field_reachability(element, span, lineage)?;
                }
                self.register_structural_type(closed, true);
                Ok(())
            }
            CanonicalSpecializationTermKind::ArrayType { count, element } => {
                let count = self.require_nonnegative_array_count(count, span)?;
                self.reserve_payload_type_identities(element, span)?;
                if count > 0 {
                    self.close_struct_field_reachability(element, span, lineage)?;
                }
                self.register_structural_type(closed, true);
                Ok(())
            }
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::BuiltinType(
                    GenericLIRBuiltinType::Unit
                    | GenericLIRBuiltinType::Bool
                    | GenericLIRBuiltinType::Int
                    | GenericLIRBuiltinType::Int32,
                )
                | CanonicalSpecializationValue::CoreScalarType(_)
                | CanonicalSpecializationValue::CoreStringType
                | CanonicalSpecializationValue::TargetCarrierType(_),
            )
            | CanonicalSpecializationTermKind::TargetPointerType { .. } => Ok(()),
            _ => Err(self.diagnostic(
                "native specialization cannot represent a reachable struct field type",
                span,
                "this field closes to a runtime type outside the current native subset",
            )),
        }
    }

    /// Closes one struct's source fields as representational metadata.
    ///
    /// This operation deliberately does not follow runtime containment. An
    /// impossible enum case can mention a struct that would form an infinite
    /// layout if stored, yet no value of that case can exist. Monomorphic LIR
    /// still needs the struct definition in order to preserve the payload
    /// slot's exact type, so definition closure and runtime reachability are
    /// separate planner obligations.
    fn close_struct_definition(
        &mut self,
        id: PlannedStructInstanceID,
        span: Option<Span>,
    ) -> Result<(), MonomorphizationPlanningError> {
        if self.structs[id.index].fields.is_some() {
            return Ok(());
        }
        let key = self.structs[id.index].key;
        let definition = self
            .program
            .struct_definition(key.source)
            .expect("a planned nominal instance retains its source definition");
        let context = self.struct_closing_context(key, span.or(Some(definition.name_span())))?;
        let source_fields = definition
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

        let mut fields = Vec::with_capacity(source_fields.len());
        for (source, type_, type_span) in source_fields {
            let type_ = self.close_term(type_, &context, type_span.or(span))?;
            fields.push(PlannedStructFieldClosure { source, type_ });
        }
        assert!(self.structs[id.index].fields.replace(fields).is_none());

        Ok(())
    }

    /// Closes a reserved definition under its exact nominal application.
    ///
    /// Direct definitions use the empty context. A generic instance key names
    /// the outer `Generic` declaration and retains the canonical arguments for
    /// its struct telescope; installing that frame closes each binder-bearing
    /// stored-field template without cloning or rewriting generic LIR.
    ///
    /// The active lineage tracks nominal source templates rather than only
    /// canonical keys. Re-entering a struct or enum through runtime-possible
    /// by-value storage is infinite even when each generic struct step changes
    /// its application.
    fn close_struct_instance(
        &mut self,
        id: PlannedStructInstanceID,
        lineage: &mut Vec<AggregateTemplate>,
    ) -> Result<(), MonomorphizationPlanningError> {
        let key = self.structs[id.index].key;
        let definition = self
            .program
            .struct_definition(key.source)
            .expect("a planned nominal instance retains its source definition");
        self.close_struct_definition(id, Some(definition.name_span()))?;
        if self.structs[id.index].runtime_reachability_closed {
            return Ok(());
        }
        let fields = self.structs[id.index]
            .fields()
            .iter()
            .zip(definition.fields())
            .map(|(closed, source)| (closed.type_(), Some(source.annotation_span())))
            .collect::<Vec<_>>();
        let template = AggregateTemplate::Struct(key.source);
        assert!(
            !lineage.contains(&template),
            "callers diagnose a by-value template re-entry before descending",
        );
        lineage.push(template);
        for (type_, span) in fields {
            if let Err(error) = self.close_struct_field_reachability(type_, span, lineage) {
                assert_eq!(lineage.pop(), Some(template));
                return Err(error);
            }
        }
        assert_eq!(lineage.pop(), Some(template));
        self.structs[id.index].metadata_identity_closure_complete = true;
        self.structs[id.index].runtime_reachability_closed = true;
        Ok(())
    }

    fn recursive_aggregate_containment_diagnostic(
        &self,
        span: Option<Span>,
    ) -> MonomorphizationPlanningError {
        self.diagnostic(
            "recursive by-value aggregate containment after specialization",
            span,
            "this runtime-possible aggregate path re-enters an active nominal template by value",
        )
    }

    /// Proves that a closed runtime leaf has its selected target capability.
    ///
    /// The check remains beside runtime reachability rather than semantic type
    /// classification: `Int` and String are always logical data, but neither
    /// enters a native plan unless the retained target has independently
    /// published the physical carrier needed by an `Int` value or String
    /// count. Metadata-only types deliberately bypass this check because their
    /// logical identities require no native carrier.
    fn require_runtime_type_target_capability(
        &self,
        closed: CanonicalSpecializationTermID,
        lace_int_layout: Option<LaceIntegerLayout>,
        span: Option<Span>,
    ) -> Result<(), MonomorphizationPlanningError> {
        match self.terms[closed.index].kind {
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::BuiltinType(GenericLIRBuiltinType::Int),
            ) => require_lace_int_runtime_layout(lace_int_layout, span)?,
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::CoreStringType,
            ) => require_string_runtime_layout(lace_int_layout, span)?,
            _ => {}
        }
        Ok(())
    }

    /// Projects the sole retained target authority to its optional `Int` fact.
    fn selected_lace_int_layout(&self) -> Option<LaceIntegerLayout> {
        self.program
            .target_description()
            .lace_data_layout()
            .map(|layout| layout.int())
    }

    fn recursive_aggregate_metadata_diagnostic(
        &self,
        span: Option<Span>,
    ) -> MonomorphizationPlanningError {
        self.diagnostic(
            "aggregate specialization requires an infinite definition graph",
            span,
            "this payload metadata re-enters one nominal template through a distinct application",
        )
    }

    /// Resolves the planned closed instance named by an aggregate operation.
    fn close_aggregate_structure(
        &mut self,
        source: GenericLIRStructID,
        type_: CanonicalSpecializationTermID,
    ) -> PlannedStructInstanceID {
        assert_eq!(
            self.struct_source_for_closed_type(type_),
            Some(source),
            "a checked aggregate operation uses an exact application of its source struct",
        );
        self.reserve_struct_instance(source, type_)
    }

    /// Follows callable and evidence edges in the specialized reachable CFG.
    ///
    /// Defined functions contribute executable graph edges. Bodyless callables
    /// instead enter their typed inventories at the first direct call or
    /// evidence position that reaches them. Control-flow closure has already
    /// removed blocks selected only by impossible enum cases. Repeated generic
    /// specializations reuse the same declaration identity without losing
    /// their per-instance call records.
    fn discover_instance_reachability(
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

        let reachable_blocks = self.instances[instance_id.index]
            .closure()
            .blocks
            .iter()
            .map(|block| block.source_block)
            .collect::<Vec<_>>();
        let mut calls = Vec::new();
        for block_id in reachable_blocks {
            let block = function
                .find_block(block_id)
                .expect("a planned reachable block belongs to its source function");
            for instruction in block.instructions() {
                let callable = match instruction.kind() {
                    GenericLIRInstructionKind::Call { callable, .. }
                    | GenericLIRInstructionKind::ForeignCall { callable, .. } => callable,
                    _ => continue,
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
                        let target = self.reserve_foreign_function(
                            *foreign,
                            PlannedExternalCallableOrigin::Call {
                                caller: instance_id,
                                instruction: instruction.result(),
                                source_span: instruction.source_span(),
                            },
                        )?;
                        Some(PlannedCallable::ForeignFunction(target))
                    }
                    GenericLIRCallableReference::CompilerOperation(operation) => {
                        let target = self.reserve_compiler_operation(
                            *operation,
                            PlannedExternalCallableOrigin::Call {
                                caller: instance_id,
                                instruction: instruction.result(),
                                source_span: instruction.source_span(),
                            },
                        )?;
                        Some(PlannedCallable::CompilerOperation(target))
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

    /// Computes the exact source blocks retained by one closed specialization.
    ///
    /// The walk is deliberately separate from ordinary body closure. It may
    /// close a switch scrutinee type because that exact nominal application is
    /// the fact which decides the outgoing edges, but it does not inspect
    /// instructions or target-block definitions. Scanning newly reachable
    /// blocks in source presentation order also makes type reservation
    /// deterministic without making that order part of CFG meaning.
    fn close_reachable_control_flow(
        &mut self,
        function: &GenericLIRFunction,
        context: &ClosingContext,
        declaration_span: Option<Span>,
    ) -> Result<HashMap<GenericLIRBlockID, PlannedTerminatorClosure>, MonomorphizationPlanningError>
    {
        let mut reachable = HashSet::from([function.entry_block_id()]);
        let mut planned = HashMap::new();
        while let Some(block) = function
            .blocks()
            .iter()
            .find(|block| reachable.contains(&block.id()) && !planned.contains_key(&block.id()))
        {
            let terminator =
                self.close_reachable_terminator(function, block, context, declaration_span)?;
            match (&terminator, block.terminator().kind()) {
                (PlannedTerminatorClosure::Branch, GenericLIRTerminatorKind::Branch(edge)) => {
                    reachable.insert(edge.target());
                }
                (
                    PlannedTerminatorClosure::ConditionalBranch,
                    GenericLIRTerminatorKind::ConditionalBranch {
                        true_destination,
                        false_destination,
                        ..
                    },
                ) => {
                    reachable.insert(true_destination.target());
                    reachable.insert(false_destination.target());
                }
                (PlannedTerminatorClosure::SwitchEnum(switch), _) => {
                    reachable.extend(switch.case_groups.iter().map(|group| group.source_target));
                }
                (
                    PlannedTerminatorClosure::Return
                    | PlannedTerminatorClosure::Unreachable { .. }
                    | PlannedTerminatorClosure::Trap,
                    _,
                ) => {}
                _ => panic!("a planned reachable terminator retains its source control-flow kind"),
            }
            assert!(
                planned.insert(block.id(), terminator).is_none(),
                "one reachable source block receives one planned terminator"
            );
        }
        Ok(planned)
    }

    /// Closes and normalizes one reachable source terminator.
    ///
    /// Source case identity is the join point between Generic LIR and the
    /// application-specific enum inventory. A group survives if that
    /// intersection is nonempty. The destination block ID is its stable source
    /// coordinate, so neither source vector position nor arm presentation is
    /// allowed to select the planned edge.
    fn close_reachable_terminator(
        &mut self,
        function: &GenericLIRFunction,
        block: &crate::GenericLIRBlock,
        context: &ClosingContext,
        declaration_span: Option<Span>,
    ) -> Result<PlannedTerminatorClosure, MonomorphizationPlanningError> {
        let source_span = block.terminator().source_span().or(declaration_span);
        Ok(match block.terminator().kind() {
            GenericLIRTerminatorKind::Return(_) => PlannedTerminatorClosure::Return,
            GenericLIRTerminatorKind::Branch(_) => PlannedTerminatorClosure::Branch,
            GenericLIRTerminatorKind::ConditionalBranch { .. } => {
                PlannedTerminatorClosure::ConditionalBranch
            }
            GenericLIRTerminatorKind::SwitchEnum {
                scrutinee,
                case_groups,
            } => {
                let scrutinee_type = self.close_runtime_type(
                    Self::source_value_type(function, *scrutinee).term(),
                    context,
                    source_span,
                )?;
                let source = case_groups
                    .first()
                    .and_then(|group| group.cases().first())
                    .expect("a validated enum switch retains one logical case")
                    .enumeration();
                let enumeration = self.reserve_enum_instance(source, scrutinee_type);
                let possible = self.enums[enumeration.index]
                    .runtime_possible_cases()
                    .iter()
                    .copied()
                    .collect::<HashSet<_>>();
                let mut surviving_groups = case_groups
                    .iter()
                    .filter_map(|group| {
                        let cases = group
                            .cases()
                            .iter()
                            .filter(|case| possible.contains(case))
                            .copied()
                            .collect::<Vec<_>>();
                        (!cases.is_empty()).then(|| PlannedEnumSwitchCaseGroup {
                            source_target: group.destination().target(),
                            cases,
                            incoming: group
                                .destination()
                                .incoming()
                                .iter()
                                .map(|incoming| match incoming {
                                    GenericLIRIncomingOperand::Value(value) => {
                                        PlannedIncomingOperand::Value(*value)
                                    }
                                    GenericLIRIncomingOperand::Payload(slot) => {
                                        PlannedIncomingOperand::Payload(*slot)
                                    }
                                })
                                .collect(),
                        })
                    })
                    .collect::<Vec<_>>();
                surviving_groups.sort_by_key(|group| {
                    group
                        .cases
                        .first()
                        .expect("a surviving switch group is nonempty")
                        .ordinal()
                });
                if surviving_groups.is_empty() {
                    PlannedTerminatorClosure::Unreachable { source: *scrutinee }
                } else {
                    PlannedTerminatorClosure::SwitchEnum(PlannedEnumSwitchClosure {
                        source_scrutinee: *scrutinee,
                        enumeration,
                        case_groups: surviving_groups,
                    })
                }
            }
            GenericLIRTerminatorKind::Unreachable { source } => {
                self.close_runtime_type(
                    Self::source_value_type(function, *source).term(),
                    context,
                    source_span,
                )?;
                PlannedTerminatorClosure::Unreachable { source: *source }
            }
            GenericLIRTerminatorKind::Trap => PlannedTerminatorClosure::Trap,
        })
    }

    /// Closes runtime definitions only after exact CFG reachability is known.
    ///
    /// Parameters and return types belong to the callable contract and are
    /// always closed. Within the body, however, only blocks selected by the
    /// application-specific control-flow walk may reserve instruction result
    /// types, nominal operations, or later callable edges.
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
        let logical_result_type = self.close_runtime_type(
            function.logical_result_type().term(),
            &context,
            declaration_span,
        )?;
        let return_type =
            self.close_runtime_type(function.return_type().term(), &context, declaration_span)?;
        let mut reachable_terminators =
            self.close_reachable_control_flow(function, &context, declaration_span)?;

        // Surviving blocks retain source presentation for deterministic dumps,
        // while exact IDs carry every semantic relation.
        let mut closed_blocks = Vec::with_capacity(reachable_terminators.len());
        let reachable_block_ids = reachable_terminators
            .keys()
            .copied()
            .collect::<HashSet<_>>();
        for block in function
            .blocks()
            .iter()
            .filter(|block| reachable_block_ids.contains(&block.id()))
        {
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
                let mut enum_case_construction = None;
                let mut array_count_type = None;
                let mut array_index_check = None;
                let mut foreign_byte_region_check = None;
                let mut foreign_byte_region_source_types = Vec::new();
                let mut array_element_operation_type = None;
                match instruction.kind() {
                    GenericLIRInstructionKind::UnitConstant
                    | GenericLIRInstructionKind::BooleanConstant(_)
                    | GenericLIRInstructionKind::IntegerConstant(_)
                    | GenericLIRInstructionKind::StringLiteral(_)
                    | GenericLIRInstructionKind::StringCodeUnitCount { .. }
                    | GenericLIRInstructionKind::StringCodeUnit { .. }
                    | GenericLIRInstructionKind::Call { .. }
                    | GenericLIRInstructionKind::ConstructTuple { .. }
                    | GenericLIRInstructionKind::ConstructArray { .. }
                    | GenericLIRInstructionKind::RepeatArray { .. }
                    | GenericLIRInstructionKind::ProjectTupleElement { .. }
                    | GenericLIRInstructionKind::UpdateTupleElement { .. } => {}
                    GenericLIRInstructionKind::ArrayCount { array_type, .. } => {
                        array_count_type = Some(self.close_runtime_type(
                            array_type.term(),
                            &context,
                            instruction.source_span().or(declaration_span),
                        )?);
                    }
                    GenericLIRInstructionKind::CheckArrayIndex {
                        index_span,
                        array_type,
                        normalized_index,
                        bounds_evidence,
                        ..
                    } => {
                        array_index_check = Some(self.close_array_index_check(
                            *array_type,
                            *normalized_index,
                            *bounds_evidence,
                            &context,
                            *index_span,
                        )?);
                    }
                    GenericLIRInstructionKind::CheckForeignByteRegionBounds {
                        source,
                        bounds_evidence,
                        ..
                    } => {
                        foreign_byte_region_check = Some(self.close_foreign_byte_region_check(
                            source.source_type(),
                            *bounds_evidence,
                            &context,
                            instruction.source_span().or(declaration_span),
                        )?);
                    }
                    GenericLIRInstructionKind::ForeignCall { arguments, .. } => {
                        for argument in arguments {
                            if let crate::GenericLIRForeignCallArgument::ByteRegion(region) =
                                argument
                            {
                                foreign_byte_region_source_types.push(self.close_runtime_type(
                                    region.source().source_type().term(),
                                    &context,
                                    instruction.source_span().or(declaration_span),
                                )?);
                            }
                        }
                    }
                    GenericLIRInstructionKind::SelectArrayElement { array_type, .. }
                    | GenericLIRInstructionKind::UpdateArrayElements { array_type, .. } => {
                        array_element_operation_type = Some(self.close_runtime_type(
                            array_type.term(),
                            &context,
                            instruction.source_span().or(declaration_span),
                        )?);
                    }
                    GenericLIRInstructionKind::ConstructStruct {
                        structure,
                        initializers,
                    } => {
                        aggregate = Some(PlannedAggregateOperation::Construct {
                            structure: self.close_aggregate_structure(*structure, result_type),
                            fields: initializers
                                .iter()
                                .map(|initializer| initializer.field())
                                .collect(),
                        });
                    }
                    GenericLIRInstructionKind::ConstructEnumCase { case, initializers } => {
                        let source = case.enumeration();
                        let enumeration = self.reserve_enum_instance(source, result_type);
                        enum_case_construction = Some(PlannedEnumCaseConstruction {
                            enumeration,
                            case: *case,
                            slots: initializers
                                .iter()
                                .map(|initializer| initializer.slot())
                                .collect(),
                        });
                    }
                    GenericLIRInstructionKind::ProjectField { base, field } => {
                        let base_type = self.close_runtime_type(
                            Self::source_value_type(function, *base).term(),
                            &context,
                            instruction.source_span().or(declaration_span),
                        )?;
                        aggregate = Some(PlannedAggregateOperation::Project {
                            structure: self.close_aggregate_structure(field.structure(), base_type),
                            field: *field,
                        });
                    }
                    GenericLIRInstructionKind::UpdateField { field, .. } => {
                        aggregate = Some(PlannedAggregateOperation::Update {
                            structure: self
                                .close_aggregate_structure(field.structure(), result_type),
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
                    enum_case_construction,
                    array_count_type,
                    array_index_check,
                    foreign_byte_region_check,
                    foreign_byte_region_source_types,
                    array_element_operation_type,
                });
            }
            let terminator = reachable_terminators
                .remove(&block.id())
                .expect("each surviving block has one precomputed terminator");
            closed_blocks.push(PlannedBlockClosure {
                source_block: block.id(),
                parameters: closed_parameters,
                instructions: closed_instructions,
                terminator,
            });
        }
        self.instances[instance_id.index].closure = Some(PlannedFunctionClosure {
            parameter_types,
            logical_result_type,
            return_type,
            blocks: closed_blocks,
        });
        assert!(
            reachable_terminators.is_empty(),
            "every planned reachable block was closed in source presentation order"
        );
        Ok(())
    }

    /// Finds the published generic type of one function-owned SSA value.
    ///
    /// Value identities are stable across parameters, block parameters, and
    /// instruction results, but their arena intentionally has no presentation
    /// coupling. Projection planning needs the base aggregate's exact applied
    /// type, so it resolves that identity explicitly instead of trying to
    /// infer struct arguments backward from the projected field.
    fn source_value_type(
        function: &crate::GenericLIRFunction,
        value: GenericLIRValueID,
    ) -> GenericLIRType {
        assert_eq!(
            value.function(),
            function.id(),
            "an SSA use belongs to its enclosing generic function",
        );
        function
            .parameters()
            .iter()
            .find(|parameter| parameter.value() == value)
            .map(|parameter| parameter.type_())
            .or_else(|| {
                function.blocks().iter().find_map(|block| {
                    block
                        .parameters()
                        .iter()
                        .find(|parameter| parameter.value() == value)
                        .map(|parameter| parameter.type_())
                        .or_else(|| {
                            block
                                .instructions()
                                .iter()
                                .find(|instruction| instruction.result() == value)
                                .map(|instruction| instruction.result_type())
                        })
                })
            })
            .expect("publication validation proves every SSA use has one typed definition")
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
                let target = self.reserve_foreign_function(
                    foreign,
                    PlannedExternalCallableOrigin::Evidence {
                        consumer,
                        witness,
                        source_span,
                    },
                )?;
                return Ok(PlannedCallable::ForeignFunction(target));
            }
            CanonicalRequirementImplementationReference::CompilerOperation(operation) => {
                let target = self.reserve_compiler_operation(
                    operation,
                    PlannedExternalCallableOrigin::Evidence {
                        consumer,
                        witness,
                        source_span,
                    },
                )?;
                return Ok(PlannedCallable::CompilerOperation(target));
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
                        GenericLIRConcreteValue::CoreScalarType(scalar) => {
                            CanonicalSpecializationValue::CoreScalarType(*scalar)
                        }
                        GenericLIRConcreteValue::CoreStringType => {
                            CanonicalSpecializationValue::CoreStringType
                        }
                        GenericLIRConcreteValue::TargetCarrierType(carrier) => {
                            CanonicalSpecializationValue::TargetCarrierType(*carrier)
                        }
                        GenericLIRConcreteValue::NominalStructType(structure) => {
                            CanonicalSpecializationValue::NominalStructType(*structure)
                        }
                        GenericLIRConcreteValue::NominalEnumType(enumeration) => {
                            CanonicalSpecializationValue::NominalEnumType(*enumeration)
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
                GenericLIRCompileTimeTermKind::TupleType { elements } => {
                    let elements = elements
                        .iter()
                        .map(|element| self.close_term(element.term(), context, span))
                        .collect::<Result<Vec<_>, _>>()?;
                    assert!(
                        !elements.is_empty(),
                        "generic LIR canonicalizes the empty structural product to Unit"
                    );
                    CanonicalSpecializationTermKind::TupleType { elements }
                }
                GenericLIRCompileTimeTermKind::ArrayType { count, element } => {
                    CanonicalSpecializationTermKind::ArrayType {
                        count: self.close_term(*count, context, span)?,
                        element: self.close_term(element.term(), context, span)?,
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
                                passing_mode: parameter.passing_mode(),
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
    /// Both signed integer types retain their distinct logical identity here:
    /// `Int32` has a target-independent width, while `Int` requires the
    /// selected target's audited Lace data layout. Semantic checking can admit
    /// `Int` as a logical data type without that optional physical capability;
    /// this native boundary must therefore report its absence instead of
    /// treating semantic readiness as target evidence. Keeping the test beside
    /// canonical closure means an intrinsic such as integer addition is folded
    /// before representability is decided, while residual symbolic structure
    /// is rejected before a partial runtime draft exists.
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
        let result_builtin = match self
            .terms
            .get(result_type.index)
            .filter(|_| result_type.owner == self.id)
            .expect("a runtime materialization result type belongs to its plan")
            .kind()
        {
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::BuiltinType(builtin),
            ) => Some(*builtin),
            _ => None,
        };
        let classifier_matches_result =
            term.type_descriptor() == CanonicalSpecializationTermType::Known(result_type);
        let materialization = match term.kind() {
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::SignedInteger {
                    type_,
                    bit_width: 32,
                    value,
                },
            ) if result_builtin == Some(GenericLIRBuiltinType::Int32)
                && classifier_matches_result
                && *type_ == result_type =>
            {
                i32::try_from(*value)
                    .ok()
                    .map(|value| PlannedRuntimeMaterialization::Int32 { source_term, value })
            }
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::SignedInteger {
                    type_,
                    bit_width,
                    value,
                },
            ) if result_builtin == Some(GenericLIRBuiltinType::Int)
                && classifier_matches_result
                && *type_ == result_type =>
            {
                plan_lace_int_materialization(
                    self.selected_lace_int_layout(),
                    source_term,
                    *bit_width,
                    *value,
                    span,
                )?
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
                GenericLIRRequirementImplementationReference::CompilerOperation(operation) => {
                    CanonicalRequirementImplementationReference::CompilerOperation(operation)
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
        planning_readiness_error(message, label, span)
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
            let function = program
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
                for (mapping, target) in witness
                    .requirements()
                    .iter()
                    .zip(&evidence.requirement_targets)
                {
                    self.assert_callable_matches_requirement(mapping.implementation(), *target);
                }
            }
            for call in &instance.calls {
                assert_eq!(
                    call.instruction.function(),
                    instance.key.template,
                    "a planned call instruction belongs to its source template"
                );
                let source_instruction = function
                    .blocks()
                    .iter()
                    .filter(|block| {
                        instance
                            .closure()
                            .blocks
                            .iter()
                            .any(|closed| closed.source_block == block.id())
                    })
                    .flat_map(|block| block.instructions())
                    .find(|instruction| instruction.result() == call.instruction)
                    .expect("a planned call retains its exact source instruction");
                let callable = match source_instruction.kind() {
                    GenericLIRInstructionKind::Call { callable, .. }
                    | GenericLIRInstructionKind::ForeignCall { callable, .. } => callable,
                    _ => panic!("a planned call identity denotes a source call instruction"),
                };
                self.assert_callable_matches_source(*callable, call.target);
            }
            let closure = instance
                .closure
                .as_ref()
                .expect("every planned instance was traversed before publication");
            assert_eq!(closure.parameter_types.len(), function.parameters().len());
            assert!(
                closure
                    .blocks
                    .iter()
                    .any(|block| block.source_block == function.entry_block_id()),
                "a planned function retains its exact entry block",
            );
            let mut previous_source_position = None;
            for closed in &closure.blocks {
                let source_position = function
                    .blocks()
                    .iter()
                    .position(|block| block.id() == closed.source_block)
                    .expect("a planned reachable block belongs to its source function");
                assert!(
                    previous_source_position.is_none_or(|previous| previous < source_position),
                    "planned reachable blocks retain deterministic source presentation",
                );
                previous_source_position = Some(source_position);
                let source = &function.blocks()[source_position];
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
                        ) => panic!("every aggregate instruction has one planned closure"),
                        (_, Some(_)) => {
                            panic!("only aggregate instructions carry a planned nominal closure")
                        }
                        (_, None) => {}
                    }
                    match (source.kind(), &closed.enum_case_construction) {
                        (
                            GenericLIRInstructionKind::ConstructEnumCase { case, initializers },
                            Some(planned),
                        ) => {
                            let enumeration = self
                                .enum_instance(planned.enumeration)
                                .expect("a planned case construction names a planned enum");
                            assert_eq!(enumeration.key().source(), case.enumeration());
                            assert_eq!(enumeration.key().type_(), closed.result_type);
                            assert_eq!(planned.case, *case);
                            assert_eq!(
                                planned.slots,
                                initializers
                                    .iter()
                                    .map(|initializer| initializer.slot())
                                    .collect::<Vec<_>>(),
                                "a planned construction retains every exact source payload slot",
                            );
                            assert!(
                                enumeration
                                    .cases()
                                    .iter()
                                    .any(|closed_case| closed_case.source() == *case),
                                "a planned construction case belongs to its complete enum closure",
                            );
                        }
                        (GenericLIRInstructionKind::ConstructEnumCase { .. }, None) => {
                            panic!("every enum construction has one planned case closure")
                        }
                        (_, Some(_)) => {
                            panic!("only enum constructions carry planned case closure")
                        }
                        (_, None) => {}
                    }
                    match (source.kind(), closed.array_index_check) {
                        (
                            GenericLIRInstructionKind::CheckArrayIndex {
                                index,
                                bounds_evidence,
                                ..
                            },
                            Some(check),
                        ) => {
                            assert!(matches!(
                                self.term(planned_value_type(function, closure, *index))
                                    .expect(
                                        "a planned Array check operand type belongs to its plan"
                                    )
                                    .kind(),
                                CanonicalSpecializationTermKind::Concrete(
                                    CanonicalSpecializationValue::BuiltinType(
                                        GenericLIRBuiltinType::Int
                                    )
                                )
                            ));
                            let CanonicalSpecializationTermKind::ArrayType { count, element } =
                                self.term(check.array_type)
                                    .expect("a planned Array check type belongs to its plan")
                                    .kind()
                            else {
                                panic!("a planned Array check retains structural Array type")
                            };
                            let _ = element;
                            assert!(matches!(
                                self.term(closed.result_type)
                                    .expect("a planned Array check result type belongs to its plan")
                                    .kind(),
                                CanonicalSpecializationTermKind::Concrete(
                                    CanonicalSpecializationValue::BuiltinType(
                                        GenericLIRBuiltinType::Int
                                    )
                                )
                            ));
                            let CanonicalSpecializationTermKind::Concrete(
                                CanonicalSpecializationValue::SignedInteger {
                                    value: count, ..
                                },
                            ) = self
                                .term(*count)
                                .expect("a published Array count belongs to its plan")
                                .kind()
                            else {
                                panic!("a published Array check has a concrete count")
                            };
                            let count = *count;
                            assert!(count >= 0, "a published Array count is nonnegative");
                            assert!(
                                count > 0,
                                "a published Array check has at least one logical element",
                            );
                            match check.bounds_evidence {
                                PlannedArrayBoundsEvidence::KnownInBounds { index } => {
                                    assert!(
                                        (0..count).contains(&index),
                                        "a planned known Array index lies within its closed count",
                                    );
                                }
                                PlannedArrayBoundsEvidence::RuntimeGuardRequired => {}
                            }
                            match bounds_evidence {
                                GenericLIRArrayBoundsEvidence::KnownInBounds => assert!(matches!(
                                    check.bounds_evidence,
                                    PlannedArrayBoundsEvidence::KnownInBounds { .. }
                                )),
                                GenericLIRArrayBoundsEvidence::RuntimeGuardRequired => assert_eq!(
                                    check.bounds_evidence,
                                    PlannedArrayBoundsEvidence::RuntimeGuardRequired,
                                ),
                                GenericLIRArrayBoundsEvidence::DeferredToSpecialization => {}
                            }
                        }
                        (GenericLIRInstructionKind::CheckArrayIndex { .. }, None) => {
                            panic!("every Array index check has one planned bounds closure")
                        }
                        (_, Some(_)) => {
                            panic!("only Array index checks carry planned bounds closure")
                        }
                        (_, None) => {}
                    }
                    match (source.kind(), closed.foreign_byte_region_check) {
                        (
                            GenericLIRInstructionKind::CheckForeignByteRegionBounds {
                                source,
                                start,
                                count,
                                bounds_evidence,
                            },
                            Some(check),
                        ) => {
                            assert_eq!(
                                planned_value_type(function, closure, source.value()),
                                check.source_type,
                                "a planned region check closes its exact source value",
                            );
                            for operand in [*start, *count] {
                                assert!(matches!(
                                    self.term(planned_value_type(function, closure, operand))
                                        .expect("a planned region bound type belongs to its plan")
                                        .kind(),
                                    CanonicalSpecializationTermKind::Concrete(
                                        CanonicalSpecializationValue::BuiltinType(
                                            GenericLIRBuiltinType::Int
                                        )
                                    )
                                ));
                            }
                            assert!(matches!(
                                self.term(closed.result_type)
                                    .expect("a planned region-check result belongs to its plan")
                                    .kind(),
                                CanonicalSpecializationTermKind::Concrete(
                                    CanonicalSpecializationValue::BuiltinType(
                                        GenericLIRBuiltinType::Unit
                                    )
                                )
                            ));
                            match self
                                .term(check.source_type)
                                .expect("a planned region source belongs to its plan")
                                .kind()
                            {
                                CanonicalSpecializationTermKind::ArrayType {
                                    count: available,
                                    element,
                                } => {
                                    assert!(matches!(
                                        self.term(*element)
                                            .expect("a planned region element belongs to its plan")
                                            .kind(),
                                        CanonicalSpecializationTermKind::Concrete(
                                            CanonicalSpecializationValue::CoreScalarType(
                                                crate::GenericLIRCoreScalar::Byte
                                            )
                                        )
                                    ));
                                    let CanonicalSpecializationTermKind::Concrete(
                                        CanonicalSpecializationValue::SignedInteger {
                                            value: available,
                                            ..
                                        },
                                    ) = self
                                        .term(*available)
                                        .expect("a planned region count belongs to its plan")
                                        .kind()
                                    else {
                                        panic!(
                                            "a published Array region has a concrete source count"
                                        )
                                    };
                                    assert!(*available >= 0);
                                    if let PlannedForeignByteRegionBoundsEvidence::KnownInBounds {
                                        start,
                                        count,
                                    } = check.bounds_evidence
                                    {
                                        assert!(
                                            start >= 0
                                                && count >= 0
                                                && start <= *available
                                                && count <= *available - start,
                                        );
                                    }
                                }
                                CanonicalSpecializationTermKind::Concrete(
                                    CanonicalSpecializationValue::CoreStringType,
                                ) => {
                                    assert!(!matches!(
                                        bounds_evidence,
                                        GenericLIRForeignByteRegionBoundsEvidence::DeferredToSpecialization {
                                            ..
                                        }
                                    ));
                                }
                                _ => panic!(
                                    "a planned region source is a fixed Byte Array or String"
                                ),
                            }
                            match bounds_evidence {
                                GenericLIRForeignByteRegionBoundsEvidence::KnownInBounds {
                                    ..
                                } => assert!(matches!(
                                    check.bounds_evidence,
                                    PlannedForeignByteRegionBoundsEvidence::KnownInBounds { .. }
                                )),
                                GenericLIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired => {
                                    assert_eq!(
                                        check.bounds_evidence,
                                        PlannedForeignByteRegionBoundsEvidence::RuntimeGuardRequired,
                                    )
                                }
                                GenericLIRForeignByteRegionBoundsEvidence::DeferredToSpecialization {
                                    ..
                                } => {}
                            }
                        }
                        (GenericLIRInstructionKind::CheckForeignByteRegionBounds { .. }, None) => {
                            panic!("every region bounds check has one planned closure")
                        }
                        (_, Some(_)) => {
                            panic!("only region bounds checks carry planned region evidence")
                        }
                        (_, None) => {}
                    }
                    match source.kind() {
                        GenericLIRInstructionKind::ForeignCall { arguments, .. } => {
                            let regions = arguments
                                .iter()
                                .filter_map(|argument| match argument {
                                    crate::GenericLIRForeignCallArgument::Value(_) => None,
                                    crate::GenericLIRForeignCallArgument::ByteRegion(region) => {
                                        Some(region)
                                    }
                                })
                                .collect::<Vec<_>>();
                            assert!(
                                !regions.is_empty(),
                                "the dedicated ForeignCall form contains at least one region",
                            );
                            assert_eq!(
                                closed.foreign_byte_region_source_types.len(),
                                regions.len(),
                                "the plan closes one source type per region operand",
                            );
                            for (region, planned_type) in regions
                                .into_iter()
                                .zip(&closed.foreign_byte_region_source_types)
                            {
                                assert_eq!(
                                    planned_value_type(function, closure, region.source().value(),),
                                    *planned_type,
                                    "a planned ForeignCall region closes its exact source type",
                                );
                            }
                        }
                        _ => assert!(
                            closed.foreign_byte_region_source_types.is_empty(),
                            "only ForeignCall carries planned region operand types",
                        ),
                    }
                    match (source.kind(), closed.array_element_operation_type) {
                        (
                            GenericLIRInstructionKind::SelectArrayElement { base, .. },
                            Some(array_type),
                        ) => {
                            assert_eq!(
                                planned_value_type(function, closure, *base),
                                array_type,
                                "a planned Array selection closes its exact base type",
                            );
                            let CanonicalSpecializationTermKind::ArrayType { element, .. } = self
                                .term(array_type)
                                .expect("a planned Array selection type belongs to its plan")
                                .kind()
                            else {
                                panic!("a planned Array selection retains structural Array type")
                            };
                            assert_eq!(
                                *element, closed.result_type,
                                "a planned Array selection produces its exact element type",
                            );
                        }
                        (
                            GenericLIRInstructionKind::UpdateArrayElements {
                                base, updates, ..
                            },
                            Some(array_type),
                        ) => {
                            assert_eq!(
                                planned_value_type(function, closure, *base),
                                array_type,
                                "a planned Array update closes its exact base type",
                            );
                            assert_eq!(
                                closed.result_type, array_type,
                                "a planned Array update preserves its exact Array type",
                            );
                            let CanonicalSpecializationTermKind::ArrayType { element, .. } = self
                                .term(array_type)
                                .expect("a planned Array update type belongs to its plan")
                                .kind()
                            else {
                                panic!("a planned Array update retains structural Array type")
                            };
                            for update in updates {
                                assert_eq!(
                                    planned_value_type(function, closure, update.value()),
                                    *element,
                                    "a planned Array replacement closes to the element type",
                                );
                            }
                        }
                        (
                            GenericLIRInstructionKind::SelectArrayElement { .. }
                            | GenericLIRInstructionKind::UpdateArrayElements { .. },
                            None,
                        ) => {
                            panic!("every Array element operation has one planned Array closure")
                        }
                        (_, Some(_)) => {
                            panic!(
                                "only Array element operations carry their planned Array closure"
                            )
                        }
                        (_, None) => {}
                    }
                    if let Some(source_term) =
                        closed
                            .materialization
                            .map(|materialization| match materialization {
                                PlannedRuntimeMaterialization::Int { source_term, .. }
                                | PlannedRuntimeMaterialization::Int32 { source_term, .. } => {
                                    source_term
                                }
                            })
                    {
                        self.term(source_term)
                            .expect("a planned runtime value retains a plan-owned source term");
                    }
                }
                match (source.terminator().kind(), &closed.terminator) {
                    (GenericLIRTerminatorKind::Return(_), PlannedTerminatorClosure::Return)
                    | (GenericLIRTerminatorKind::Branch(_), PlannedTerminatorClosure::Branch)
                    | (
                        GenericLIRTerminatorKind::ConditionalBranch { .. },
                        PlannedTerminatorClosure::ConditionalBranch,
                    )
                    | (
                        GenericLIRTerminatorKind::Unreachable { .. },
                        PlannedTerminatorClosure::Unreachable { .. },
                    )
                    | (GenericLIRTerminatorKind::Trap, PlannedTerminatorClosure::Trap) => {}
                    (
                        GenericLIRTerminatorKind::SwitchEnum {
                            scrutinee,
                            case_groups,
                        },
                        PlannedTerminatorClosure::SwitchEnum(planned),
                    ) => {
                        assert_eq!(planned.source_scrutinee, *scrutinee);
                        let enumeration = self
                            .enum_instance(planned.enumeration)
                            .expect("a planned switch names one enum instance");
                        let source_enum = case_groups
                            .first()
                            .and_then(|group| group.cases().first())
                            .expect("a source switch retains one case")
                            .enumeration();
                        assert_eq!(enumeration.key().source(), source_enum);
                        assert_eq!(
                            enumeration.key().type_(),
                            planned_value_type(function, closure, *scrutinee),
                            "a planned switch enum closes its exact scrutinee type",
                        );
                        assert!(
                            !enumeration.runtime_possible_cases().is_empty(),
                            "a switch remains only when its exact enum application is inhabited",
                        );
                        assert!(
                            !planned.case_groups.is_empty(),
                            "an inhabited planned switch retains at least one case group",
                        );
                        let planned_case_count = planned
                            .case_groups
                            .iter()
                            .map(|group| group.cases.len())
                            .sum::<usize>();
                        let planned_cases = planned
                            .case_groups
                            .iter()
                            .flat_map(|group| group.cases.iter())
                            .copied()
                            .collect::<HashSet<_>>();
                        assert_eq!(
                            planned_cases.len(),
                            enumeration.runtime_possible_cases().len(),
                            "a planned switch retains each possible case once",
                        );
                        assert_eq!(
                            planned_case_count,
                            planned_cases.len(),
                            "a planned switch does not duplicate a possible source case",
                        );
                        assert!(
                            enumeration
                                .runtime_possible_cases()
                                .iter()
                                .all(|case| planned_cases.contains(case)),
                            "a planned switch covers exactly the cases possible for its application",
                        );
                        let mut previous_ordinal = None;
                        for group in &planned.case_groups {
                            let source_group = case_groups
                                .iter()
                                .find(|source| source.destination().target() == group.source_target)
                                .expect(
                                    "a planned switch group retains its stable source destination",
                                );
                            let expected_cases = source_group
                                .cases()
                                .iter()
                                .filter(|case| enumeration.runtime_possible_cases().contains(case))
                                .copied()
                                .collect::<Vec<_>>();
                            assert_eq!(
                                group.cases, expected_cases,
                                "a surviving group retains its exact possible source-case subset",
                            );
                            assert_eq!(
                                group.incoming,
                                source_group
                                    .destination()
                                    .incoming()
                                    .iter()
                                    .map(|incoming| match incoming {
                                        GenericLIRIncomingOperand::Value(value) => {
                                            PlannedIncomingOperand::Value(*value)
                                        }
                                        GenericLIRIncomingOperand::Payload(slot) => {
                                            PlannedIncomingOperand::Payload(*slot)
                                        }
                                    })
                                    .collect::<Vec<_>>(),
                                "a surviving group retains its exact incoming provenance",
                            );
                            let ordinal = group
                                .cases
                                .first()
                                .expect("a surviving group is nonempty")
                                .ordinal();
                            assert!(
                                previous_ordinal.is_none_or(|previous| previous < ordinal),
                                "surviving groups are ordered by first source-case ordinal",
                            );
                            previous_ordinal = Some(ordinal);
                        }
                    }
                    (
                        GenericLIRTerminatorKind::SwitchEnum {
                            scrutinee,
                            case_groups,
                        },
                        PlannedTerminatorClosure::Unreachable { source },
                    ) => {
                        assert_eq!(
                            scrutinee, source,
                            "an empty specialized switch terminates on its exact scrutinee",
                        );
                        let source_enum = case_groups
                            .first()
                            .and_then(|group| group.cases().first())
                            .expect("a source switch retains one case")
                            .enumeration();
                        let enumeration = self
                            .enum_instance_for_type(planned_value_type(
                                function, closure, *scrutinee,
                            ))
                            .expect("an empty planned switch retains its exact enum instance");
                        assert_eq!(enumeration.key().source(), source_enum);
                        assert!(
                            enumeration.runtime_possible_cases().is_empty(),
                            "only an uninhabited enum application erases every switch group",
                        );
                    }
                    _ => panic!(
                        "each planned terminator closure matches its exact generic-LIR source kind"
                    ),
                }
            }

            // Recompute reachability from the retained entry and planned edge
            // set. This catches both missing targets and surplus source blocks;
            // neither presentation order nor the original unpruned CFG may
            // serve as an accidental authority after specialization.
            let planned_block_ids = closure
                .blocks
                .iter()
                .map(|block| block.source_block)
                .collect::<HashSet<_>>();
            assert_eq!(
                planned_block_ids.len(),
                closure.blocks.len(),
                "a planned specialization retains each reachable source block once",
            );
            let mut expected_reachable = HashSet::new();
            let mut pending = vec![function.entry_block_id()];
            while let Some(block_id) = pending.pop() {
                if !expected_reachable.insert(block_id) {
                    continue;
                }
                let closed = closure
                    .blocks
                    .iter()
                    .find(|block| block.source_block == block_id)
                    .expect("every planned control-flow target has a retained block");
                let source = function
                    .find_block(block_id)
                    .expect("a planned block belongs to its source function");
                match (&closed.terminator, source.terminator().kind()) {
                    (
                        PlannedTerminatorClosure::Branch,
                        GenericLIRTerminatorKind::Branch(destination),
                    ) => pending.push(destination.target()),
                    (
                        PlannedTerminatorClosure::ConditionalBranch,
                        GenericLIRTerminatorKind::ConditionalBranch {
                            true_destination,
                            false_destination,
                            ..
                        },
                    ) => {
                        pending.push(true_destination.target());
                        pending.push(false_destination.target());
                    }
                    (PlannedTerminatorClosure::SwitchEnum(switch), _) => {
                        pending.extend(switch.case_groups.iter().map(|group| group.source_target))
                    }
                    (
                        PlannedTerminatorClosure::Return
                        | PlannedTerminatorClosure::Unreachable { .. }
                        | PlannedTerminatorClosure::Trap,
                        _,
                    ) => {}
                    _ => {
                        panic!("a planned reachability edge retains its source terminator category")
                    }
                }
            }
            assert_eq!(
                planned_block_ids, expected_reachable,
                "the planned block set is exactly the specialization-specific reachable CFG",
            );
        }
        let expected_runtime_possible_cases =
            expected_runtime_possible_enum_cases(program, &self.terms, &self.enums, &self.structs);
        for (index, enumeration) in self.enums.iter().enumerate() {
            assert_eq!(
                enumeration.id,
                PlannedEnumInstanceID::new(self.id, index),
                "planned enum identity matches its arena slot",
            );
            let source = program
                .enum_definition(enumeration.key.source)
                .expect("a planned enum key names a generic-LIR definition");
            let term = self
                .term(enumeration.key.type_)
                .expect("a planned enum key retains a plan-owned type term");
            let closed_source = match term.kind() {
                CanonicalSpecializationTermKind::Concrete(
                    CanonicalSpecializationValue::NominalEnumType(id),
                ) => Some(*id),
                CanonicalSpecializationTermKind::Specialization { declaration, .. } => {
                    enum_source_for_generic_declaration(program, *declaration)
                }
                _ => None,
            };
            assert_eq!(
                closed_source,
                Some(source.id()),
                "a planned enum key denotes an exact application of its source definition",
            );
            assert_eq!(enumeration.cases().len(), source.cases().len());
            for (closed, source_case) in enumeration.cases().iter().zip(source.cases()) {
                assert_eq!(
                    closed.source(),
                    source_case.id(),
                    "a planned enum retains every source case in declaration order",
                );
                assert_eq!(closed.payload().len(), source_case.payload().len());
                for (closed_slot, source_slot) in closed.payload().iter().zip(source_case.payload())
                {
                    assert_eq!(
                        closed_slot.source(),
                        source_slot.id(),
                        "a planned case retains every source payload slot in order",
                    );
                    self.term(closed_slot.type_())
                        .expect("a planned payload type belongs to the same plan");
                }
            }
            assert_eq!(
                enumeration.runtime_possible_cases(),
                expected_runtime_possible_cases[index],
                "runtime-possible cases equal the exact source-bounded least-fixed-point result",
            );
            assert!(
                enumeration.metadata_identity_closure_complete,
                "every planned enum has a finite complete payload-type definition graph",
            );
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
            let closed_source = match term.kind() {
                CanonicalSpecializationTermKind::Concrete(
                    CanonicalSpecializationValue::NominalStructType(id),
                ) => Some(*id),
                CanonicalSpecializationTermKind::Specialization { declaration, .. } => {
                    struct_source_for_generic_declaration(program, *declaration)
                }
                _ => None,
            };
            assert_eq!(
                closed_source,
                Some(source.id()),
                "a planned nominal key denotes an exact application of its source definition",
            );
            let fields = structure
                .fields
                .as_ref()
                .expect("every planned nominal instance was closed before publication");
            assert!(
                structure.metadata_identity_closure_complete,
                "every planned struct has a finite complete field-type definition graph",
            );
            assert_eq!(fields.len(), source.fields().len());
            for (closed, source_field) in fields.iter().zip(source.fields()) {
                assert_eq!(closed.source, source_field.id());
                self.term(closed.type_)
                    .expect("a planned stored-field type belongs to the same plan");
            }
        }
        let mut structural_positions = HashMap::new();
        for (index, structural) in self.structural_types.iter().enumerate() {
            assert!(
                structural_positions.insert(*structural, index).is_none(),
                "each retained structural shape appears once"
            );
            let term = self
                .term(*structural)
                .expect("a structural shape belongs to its specialization plan");
            let children = match term.kind() {
                CanonicalSpecializationTermKind::TupleType { elements } => {
                    assert!(!elements.is_empty());
                    elements.as_slice()
                }
                CanonicalSpecializationTermKind::ArrayType { count, element } => {
                    let count = self
                        .term(*count)
                        .expect("a retained Array count belongs to its plan");
                    assert!(matches!(
                        count.kind(),
                        CanonicalSpecializationTermKind::Concrete(
                            CanonicalSpecializationValue::SignedInteger { value, .. }
                        ) if *value >= 0
                    ));
                    std::slice::from_ref(element)
                }
                _ => panic!("the structural registry contains only tuple and Array types"),
            };
            for child in children {
                if matches!(
                    self.term(*child)
                        .expect("a structural child belongs to its plan")
                        .kind(),
                    CanonicalSpecializationTermKind::TupleType { .. }
                        | CanonicalSpecializationTermKind::ArrayType { .. }
                ) {
                    assert!(
                        structural_positions
                            .get(child)
                            .is_some_and(|position| *position < index),
                        "a nested tuple or Array descriptor precedes its parent shape"
                    );
                }
            }
        }
        assert!(
            self.runtime_layout_structural_types
                .iter()
                .all(|type_| structural_positions.contains_key(type_)),
            "every runtime-layout shape is retained in the structural registry",
        );
        for root in &self.roots {
            self.instance(*root)
                .expect("a monomorphization root belongs to its plan");
        }
        // Calls and evidence above first prove their exact source-to-plan
        // correspondence. The external inventory audit can then consume that
        // trusted graph to replay global first-reachability order.
        self.assert_external_callable_invariants(program);
    }

    /// Proves the bodyless arenas, symbol interning, and global order together.
    fn assert_external_callable_invariants(&self, program: &GenericLIRProgram) {
        let mut source_foreign = HashSet::new();
        for (index, foreign) in self.foreign_functions.iter().enumerate() {
            assert_eq!(
                foreign.id,
                PlannedForeignFunctionID::new(self.id, index),
                "a planned foreign function occupies its owner-qualified arena slot"
            );
            assert!(
                source_foreign.insert(foreign.source),
                "one generic-LIR foreign declaration has one planned identity"
            );
            let source = program
                .foreign_function_declaration(foreign.source)
                .expect("a planned foreign function retains its generic-LIR declaration");
            assert_eq!(foreign.parameter_types.len(), source.parameters().len());
            for type_ in &foreign.parameter_types {
                if let PlannedForeignParameterType::Value(type_) = type_ {
                    self.term(*type_)
                        .expect("a planned foreign value parameter type belongs to its plan");
                }
            }
            self.term(foreign.return_type)
                .expect("a planned foreign result type belongs to its plan");
            let symbol = self
                .foreign_symbol_contract(foreign.symbol_contract)
                .expect("a planned foreign function names its plan's symbol contract");
            assert_eq!(
                symbol.contract(),
                source.linkage().symbol_contract(),
                "a planned foreign linkage retains the exact checked symbol contract"
            );
            self.assert_external_origin(
                program,
                foreign.origin,
                PlannedCallable::ForeignFunction(foreign.id),
            );
        }

        let mut source_operations = HashSet::new();
        for (index, operation) in self.compiler_operations.iter().enumerate() {
            assert_eq!(
                operation.id,
                PlannedCompilerOperationID::new(self.id, index),
                "a planned compiler operation occupies its owner-qualified arena slot"
            );
            assert!(
                source_operations.insert(operation.source),
                "one generic-LIR compiler operation has one planned identity"
            );
            let source = program
                .compiler_operation_declaration(operation.source)
                .expect("a planned compiler operation retains authenticated source metadata");
            assert_eq!(operation.parameter_types.len(), source.parameters().len());
            for type_ in &operation.parameter_types {
                self.term(*type_)
                    .expect("a planned compiler-operation parameter type belongs to its plan");
            }
            self.term(operation.return_type)
                .expect("a planned compiler-operation result type belongs to its plan");
            assert_eq!(
                operation.scalar_outcome,
                source.scalar_outcome(),
                "a planned compiler operation preserves exact scalar outcome evidence",
            );
            assert_eq!(
                operation.scalar_range,
                source.scalar_range(),
                "a planned compiler operation preserves exact scalar range evidence",
            );
            self.assert_external_origin(
                program,
                operation.origin,
                PlannedCallable::CompilerOperation(operation.id),
            );
        }

        let mut symbol_names = HashSet::new();
        for (index, symbol) in self.foreign_symbol_contracts.iter().enumerate() {
            assert_eq!(
                symbol.id,
                PlannedForeignSymbolContractID::new(self.id, index),
                "a planned symbol contract occupies its owner-qualified arena slot"
            );
            assert!(
                symbol_names.insert(symbol.contract.symbol().as_bytes()),
                "planned foreign symbol contracts have unique exact byte names"
            );
            let first = self
                .foreign_function(symbol.first_declaration)
                .expect("a symbol contract's first declaration belongs to its plan");
            assert_eq!(first.symbol_contract, symbol.id);
            assert_eq!(
                program
                    .foreign_function_declaration(first.source)
                    .expect("a first foreign declaration retains generic-LIR metadata")
                    .linkage()
                    .symbol_contract(),
                symbol.contract(),
            );
        }

        // Replay the planner's public graph order: each instance exposes
        // evidence before source calls, and instance arena order is the
        // reachability worklist order. Keeping only the first occurrence of an
        // external identity reconstructs the cross-kind discovery ledger
        // without depending on either kind-specific arena.
        let mut replayed_ledger = Vec::new();
        let mut replayed_origins = Vec::new();
        let mut replayed_identities = HashSet::new();
        for instance in &self.instances {
            let function = program
                .function(instance.key.template)
                .expect("a planned instance retains its generic-LIR template");
            let evidence_source_span = match instance.origin {
                PlannedFunctionOrigin::Root { source_span, .. }
                | PlannedFunctionOrigin::Call { source_span, .. }
                | PlannedFunctionOrigin::Evidence { source_span, .. } => {
                    source_span.or(function.source_span())
                }
            };
            for evidence in &instance.evidence {
                for target in &evidence.requirement_targets {
                    let Some(external) = PlannedExternalCallable::from_callable(*target) else {
                        continue;
                    };
                    if replayed_identities.insert(external) {
                        replayed_ledger.push(external);
                        replayed_origins.push((
                            external,
                            PlannedExternalCallableOrigin::Evidence {
                                consumer: instance.id,
                                witness: evidence.witness,
                                source_span: evidence_source_span,
                            },
                        ));
                    }
                }
            }
            for call in &instance.calls {
                let Some(external) = PlannedExternalCallable::from_callable(call.target) else {
                    continue;
                };
                if replayed_identities.insert(external) {
                    let source_span = function
                        .blocks()
                        .iter()
                        .flat_map(|block| block.instructions())
                        .find(|instruction| instruction.result() == call.instruction)
                        .expect("a planned external call retains its source instruction")
                        .source_span();
                    replayed_ledger.push(external);
                    replayed_origins.push((
                        external,
                        PlannedExternalCallableOrigin::Call {
                            caller: instance.id,
                            instruction: call.instruction,
                            source_span,
                        },
                    ));
                }
            }
        }
        assert_eq!(
            self.external_callables, replayed_ledger,
            "the external ledger preserves global first-reachability order"
        );
        for (callable, expected_origin) in replayed_origins {
            let retained_origin = match callable {
                PlannedExternalCallable::ForeignFunction(id) => {
                    self.foreign_function(id)
                        .expect("the replayed foreign identity belongs to this plan")
                        .origin
                }
                PlannedExternalCallable::CompilerOperation(id) => {
                    self.compiler_operation(id)
                        .expect("the replayed compiler-operation identity belongs to this plan")
                        .origin
                }
            };
            assert_eq!(
                retained_origin, expected_origin,
                "a planned external origin is its exact first-reachability edge"
            );
        }

        let expected_inventory = self
            .foreign_functions
            .iter()
            .map(|foreign| PlannedExternalCallable::ForeignFunction(foreign.id))
            .chain(
                self.compiler_operations
                    .iter()
                    .map(|operation| PlannedExternalCallable::CompilerOperation(operation.id)),
            )
            .collect::<HashSet<_>>();
        let actual = self
            .external_callables
            .iter()
            .copied()
            .collect::<HashSet<_>>();
        assert_eq!(
            self.external_callables.len(),
            expected_inventory.len(),
            "the external first-reachability ledger contains each declaration once"
        );
        assert_eq!(
            actual, expected_inventory,
            "the external first-reachability ledger contains every typed inventory entry"
        );
        for callable in &self.external_callables {
            match callable {
                PlannedExternalCallable::ForeignFunction(id) => {
                    self.foreign_function(*id)
                        .expect("the external ledger resolves each planned foreign identity");
                }
                PlannedExternalCallable::CompilerOperation(id) => {
                    self.compiler_operation(*id).expect(
                        "the external ledger resolves each planned compiler-operation identity",
                    );
                }
            }
        }
    }

    /// Checks that the retained first edge resolves and selects this identity.
    fn assert_external_origin(
        &self,
        program: &GenericLIRProgram,
        origin: PlannedExternalCallableOrigin,
        callable: PlannedCallable,
    ) {
        match origin {
            PlannedExternalCallableOrigin::Call {
                caller,
                instruction,
                ..
            } => {
                let caller = self
                    .instance(caller)
                    .expect("a planned external call origin belongs to the same plan");
                assert_eq!(instruction.function(), caller.key.template);
                let instruction = program
                    .function(caller.key.template)
                    .expect("an external call origin retains its generic-LIR template")
                    .blocks()
                    .iter()
                    .flat_map(|block| block.instructions())
                    .find(|candidate| candidate.result() == instruction)
                    .expect("an external origin names its exact source instruction");
                let source = match instruction.kind() {
                    GenericLIRInstructionKind::Call { callable, .. }
                    | GenericLIRInstructionKind::ForeignCall { callable, .. } => callable,
                    _ => panic!("an external call origin names a source call"),
                };
                self.assert_callable_matches_source(*source, callable);
            }
            PlannedExternalCallableOrigin::Evidence {
                consumer, witness, ..
            } => {
                self.instance(consumer)
                    .expect("a planned external evidence origin belongs to the same plan");
                let witness = self
                    .witness(witness)
                    .expect("a planned external evidence origin retains its closed witness");
                assert!(
                    witness.requirements().iter().any(|mapping| {
                        self.requirement_implementation_matches_callable(
                            mapping.implementation(),
                            callable,
                        )
                    }),
                    "an external evidence origin's witness selects that exact declaration"
                );
            }
        }
    }

    fn assert_callable_matches_source(
        &self,
        source: GenericLIRCallableReference,
        planned: PlannedCallable,
    ) {
        match (source, planned) {
            (GenericLIRCallableReference::Function(source), PlannedCallable::Function(target)) => {
                let target = self
                    .instance(target)
                    .expect("a planned call target belongs to the same plan");
                assert_eq!(
                    target.key.template,
                    source.template(),
                    "a planned function call retains its selected source template"
                );
            }
            (
                GenericLIRCallableReference::ForeignFunction(source),
                PlannedCallable::ForeignFunction(target),
            ) => assert_eq!(
                self.foreign_function(target)
                    .expect("a planned external call targets its own plan")
                    .source,
                source,
                "a planned call retains the external declaration selected in generic LIR"
            ),
            (
                GenericLIRCallableReference::CompilerOperation(source),
                PlannedCallable::CompilerOperation(target),
            ) => assert_eq!(
                self.compiler_operation(target)
                    .expect("a planned external call targets its own plan")
                    .source,
                source,
                "a planned call retains the external declaration selected in generic LIR"
            ),
            (
                GenericLIRCallableReference::KernelIntrinsic(source),
                PlannedCallable::KernelIntrinsic(target),
            ) => assert_eq!(source, target),
            _ => panic!("a planned call retains the callable kind selected in generic LIR"),
        }
    }

    fn assert_callable_matches_requirement(
        &self,
        source: CanonicalRequirementImplementationReference,
        planned: PlannedCallable,
    ) {
        let belongs_to_plan = match planned {
            PlannedCallable::Function(id) => self.instance(id).is_some(),
            PlannedCallable::ForeignFunction(id) => self.foreign_function(id).is_some(),
            PlannedCallable::CompilerOperation(id) => self.compiler_operation(id).is_some(),
            PlannedCallable::KernelIntrinsic(_) => true,
        };
        assert!(
            belongs_to_plan,
            "planned evidence targets belong to the same plan"
        );
        assert!(
            self.requirement_implementation_matches_callable(source, planned),
            "planned evidence retains each exact positional requirement target"
        );
    }

    fn requirement_implementation_matches_callable(
        &self,
        source: CanonicalRequirementImplementationReference,
        planned: PlannedCallable,
    ) -> bool {
        match (source, planned) {
            (
                CanonicalRequirementImplementationReference::Function {
                    template,
                    environment,
                },
                PlannedCallable::Function(target),
            ) => self.instance(target).is_some_and(|target| {
                target.key.template == template && target.key.environment == environment
            }),
            (
                CanonicalRequirementImplementationReference::ForeignFunction(source),
                PlannedCallable::ForeignFunction(target),
            ) => self
                .foreign_function(target)
                .is_some_and(|target| target.source == source),
            (
                CanonicalRequirementImplementationReference::CompilerOperation(source),
                PlannedCallable::CompilerOperation(target),
            ) => self
                .compiler_operation(target)
                .is_some_and(|target| target.source == source),
            (
                CanonicalRequirementImplementationReference::KernelIntrinsic(source),
                PlannedCallable::KernelIntrinsic(target),
            ) => source == target,
            (CanonicalRequirementImplementationReference::Generic { .. }, _) => false,
            _ => false,
        }
    }
}

/// Plans one concrete Lace `Int` only from target-authenticated layout evidence.
///
/// Taking the optional layout rather than a [`TargetDescription`] makes the
/// capability boundary independently testable without adding a way for
/// downstream crates to manufacture target authority. Absence is an ordinary
/// native-readiness failure: semantic checking deliberately owns only the
/// target-independent fact that `Int` is a logical data type.
///
fn plan_lace_int_materialization(
    layout: Option<LaceIntegerLayout>,
    source_term: CanonicalSpecializationTermID,
    bit_width: u16,
    value: i128,
    span: Option<Span>,
) -> Result<Option<PlannedRuntimeMaterialization>, MonomorphizationPlanningError> {
    let Some(layout) = layout else {
        return Err(planning_readiness_error(
            "native specialization cannot materialize Lace `Int` for the selected target",
            "this value requires an audited target layout for Lace `Int`",
            span,
        ));
    };

    Ok(
        (bit_width == layout.bit_width() && layout.contains_i128(value))
            .then_some(PlannedRuntimeMaterialization::Int { source_term, value }),
    )
}

/// Requires the optional physical capability for one reachable Lace `Int`.
///
/// This option-consuming boundary is intentionally narrower than
/// [`TargetDescription`]. Production traversal derives the option from the
/// retained target authority, while tests can exercise its absence without
/// teaching any downstream phase how to forge an unaudited target.
fn require_lace_int_runtime_layout(
    layout: Option<LaceIntegerLayout>,
    span: Option<Span>,
) -> Result<(), MonomorphizationPlanningError> {
    layout.map(|_| ()).ok_or_else(|| {
        planning_readiness_error(
            "native specialization cannot represent Lace `Int` for the selected target",
            "this reachable runtime type requires an audited target layout for Lace `Int`",
            span,
        )
    })
}

/// Requires the Lace `Int` carrier embedded in a reachable String descriptor.
///
/// The String-specific diagnostic keeps a signature-only capability failure at
/// the source type that demands the layout, rather than presenting it as a
/// later literal, monomorphic-seal, or LLVM failure.
fn require_string_runtime_layout(
    layout: Option<LaceIntegerLayout>,
    span: Option<Span>,
) -> Result<(), MonomorphizationPlanningError> {
    layout.map(|_| ()).ok_or_else(|| {
        planning_readiness_error(
            "native specialization cannot represent `Core.String` for the selected target",
            "this reachable String type requires an audited target layout for its Lace `Int` count",
            span,
        )
    })
}

/// Builds one source-anchored failure at the native-planning boundary.
///
fn planning_readiness_error(
    message: impl Into<String>,
    label: impl Into<String>,
    span: Option<Span>,
) -> MonomorphizationPlanningError {
    MonomorphizationPlanningError {
        diagnostics: vec![Diagnostic::new(
            Severity::Error,
            message,
            Label::new(
                span.expect("reachable source generic LIR has a diagnostic anchor"),
                label,
            ),
        )],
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
mod external_callable_contract;

#[cfg(test)]
mod tests {
    use std::collections::HashSet;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    use lace_frontend_test_support::parse_plain_module;
    use lace_sema::{
        check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
        KernelSyntaxInput, KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput,
        ParsedScrapSyntaxInput, SemanticProgramInput, EMBEDDED_KERNEL_SOURCE,
        EMBEDDED_KERNEL_SOURCE_NAME,
    };
    use lace_source::{BytePosition, SourceManager};
    use lace_target::{resolve_target, ForeignCallingConvention, Target};

    use super::*;
    use crate::generic_cfg_test_support::{
        block_named, function_named, generic_diamond_program, BlockPresentation,
    };
    use crate::{GenericLIRCompilerOperationKind, GenericLIRScalarBoundaryOperation};

    const C_SOURCE: &str = "target(c_int) type Int;\n\
                            target(c_size) type Size;\n\
                            target(c_raw_pointer) type RawPtr;\n\
                            target(c_pointer) type Ptr<T>;\n\
                            target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";

    const PRUNED_SWITCH_SOURCE: &str = "enum Select<Maybe, Value> {\n\
                                            case Never(Maybe)\n\
                                            case Later(Value)\n\
                                            case Last(Value)\n\
                                        }\n\
                                        enum Impossible {}\n\
                                        func classify<Maybe, Value>(value: Select<Maybe, Value>) -> Int32 {\n\
                                            return match value {\n\
                                            case .Never(_): 0\n\
                                            case .Later(_): 1\n\
                                            case .Last(_): 2\n\
                                            }\n\
                                        }\n\
                                        func use(value: Select<Impossible, Int32>) -> Int32 {\n\
                                            return classify<Impossible, Int32>(value)\n\
                                        }\n";

    #[test]
    fn absent_lace_int_layout_is_a_structured_materialization_readiness_error() {
        let span = test_span("42");
        let source_term = CanonicalSpecializationTermID::new(MonomorphizationPlanID(0), 0);
        let error = plan_lace_int_materialization(None, source_term, 64, 42, Some(span))
            .expect_err("a target without audited Lace data layout cannot materialize Int");
        let [diagnostic] = error.diagnostics() else {
            panic!("missing Lace Int layout should produce one focused diagnostic")
        };

        assert_eq!(
            diagnostic.message(),
            "native specialization cannot materialize Lace `Int` for the selected target"
        );
        assert_eq!(
            diagnostic.primary().message(),
            "this value requires an audited target layout for Lace `Int`"
        );
        assert_eq!(diagnostic.primary().span(), span);
    }

    #[test]
    fn reachable_checked_int32_input_requires_a_lace_int_layout() {
        if resolve_target(Target::Host).lace_data_layout().is_none() {
            return;
        }
        let program = lower_with_core(
            "func narrow(value: Int) -> Core.Result<Int32, Core.IntegerConversionError> {
                 return Core.checked_int32(value)
             }",
        );
        let operation = program
            .compiler_operation_declarations()
            .iter()
            .find(|operation| {
                operation.kind()
                    == GenericLIRCompilerOperationKind::ScalarBoundary(
                        GenericLIRScalarBoundaryOperation::CoreInt32FromLaceInt,
                    )
            })
            .expect("generic LIR retains the authenticated narrowing operation");
        let span = operation.signature_span();
        let mut planner = Planner::new(&program);
        let input = planner
            .close_term(
                operation.parameters()[0].type_().term(),
                &ClosingContext::default(),
                Some(span),
            )
            .expect("the operation has a closed logical input type");

        // Reserving a reachable compiler operation closes its parameter types
        // for runtime use. Exercise that step without the selected Int layout.
        let error = planner
            .close_runtime_type_reachability_with_lace_int_layout(
                input,
                Some(span),
                &mut Vec::new(),
                None,
            )
            .expect_err("a reachable narrowing input needs an audited Lace Int layout");
        let [diagnostic] = error.diagnostics() else {
            panic!("the missing layout should produce one readiness diagnostic")
        };
        assert_eq!(
            diagnostic.message(),
            "native specialization cannot represent Lace `Int` for the selected target"
        );
        assert_eq!(diagnostic.primary().span(), span);
    }

    #[test]
    fn nested_tuple_int_without_layout_fails_during_runtime_reachability() {
        let program = lower(
            "func relay(value: Tuple<Int, Bool>) -> Tuple<Int, Bool> {\n\
                 return value\n\
             }\n",
        );
        let (_, function) = direct_function_named(&program, "relay");
        let span = function
            .source_span()
            .expect("the runtime tuple fixture has a declaration span");
        let mut planner = Planner::new(&program);
        let closed = planner
            .close_term(
                function.parameters()[0].type_().term(),
                &ClosingContext::default(),
                Some(span),
            )
            .expect("the nested tuple is a closed compile-time type");
        let error = planner
            .close_runtime_type_reachability_with_lace_int_layout(
                closed,
                Some(span),
                &mut Vec::new(),
                None,
            )
            .expect_err("a nested runtime Int requires selected target layout evidence");
        let [diagnostic] = error.diagnostics() else {
            panic!("missing nested Lace Int layout should produce one focused diagnostic")
        };

        assert_eq!(
            diagnostic.message(),
            "native specialization cannot represent Lace `Int` for the selected target"
        );
        assert_eq!(
            diagnostic.primary().message(),
            "this reachable runtime type requires an audited target layout for Lace `Int`"
        );
        assert_eq!(diagnostic.primary().span(), span);
    }

    #[test]
    fn string_signature_without_layout_fails_during_runtime_reachability() {
        let program = lower_with_core(
            "func relay(value: String) -> String {\n\
                 return value\n\
             }\n",
        );
        let (_, function) = direct_function_named(&program, "relay");
        let span = function
            .source_span()
            .expect("the reachable String signature has a declaration span");
        let mut planner = Planner::new(&program);
        let closed = planner
            .close_term(
                function.parameters()[0].type_().term(),
                &ClosingContext::default(),
                Some(span),
            )
            .expect("the authenticated String type is a closed compile-time term");
        let error = planner
            .close_runtime_type_reachability_with_lace_int_layout(
                closed,
                Some(span),
                &mut Vec::new(),
                None,
            )
            .expect_err("a String descriptor requires selected Lace Int layout evidence");
        let [diagnostic] = error.diagnostics() else {
            panic!("missing String count layout should produce one focused diagnostic")
        };

        assert_eq!(
            diagnostic.message(),
            "native specialization cannot represent `Core.String` for the selected target"
        );
        assert_eq!(
            diagnostic.primary().message(),
            "this reachable String type requires an audited target layout for its Lace `Int` count"
        );
        assert_eq!(diagnostic.primary().span(), span);
    }

    #[test]
    fn an_unreached_generic_bodyless_call_does_not_enter_the_plan() {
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
            .expect("an unreached generic body should not affect the finite reachable graph");
        assert!(plan.foreign_functions().is_empty());
        assert!(plan.compiler_operations().is_empty());
        assert!(plan.foreign_symbol_contracts().is_empty());
        assert!(plan.external_callables().is_empty());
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

    fn scalar_plan() -> (GenericLIRProgram, MonomorphizationPlan) {
        let program = crate::external_callable_test_support::lower_scalar_program(
            "import C\n\
             func to_size(value: Int) -> Core.Result<C.Size, Core.IntegerConversionError> {\n\
                 return C.size(value)\n\
             }\n",
        );
        let plan = plan_monomorphic_specializations(&program)
            .expect("the reachable C.size boundary should enter the plan");
        (program, plan)
    }

    fn planned_scalar_operation_index(
        program: &GenericLIRProgram,
        plan: &MonomorphizationPlan,
        kind: GenericLIRScalarBoundaryOperation,
    ) -> usize {
        plan.compiler_operations
            .iter()
            .position(|operation| {
                program
                    .compiler_operation_declaration(operation.source)
                    .is_some_and(|source| {
                        source.kind() == GenericLIRCompilerOperationKind::ScalarBoundary(kind)
                    })
            })
            .expect("the scalar plan retains the requested compiler operation")
    }

    #[test]
    #[should_panic(
        expected = "a planned compiler operation preserves exact scalar outcome evidence"
    )]
    fn publication_rejects_scalar_outcome_corruption_at_the_planning_handoff() {
        let (program, mut plan) = scalar_plan();
        let index = planned_scalar_operation_index(
            &program,
            &plan,
            GenericLIRScalarBoundaryOperation::CSizeFromLaceInt,
        );
        let evidence = plan.compiler_operations[index]
            .scalar_outcome
            .as_mut()
            .expect("C.size retains checked outcome evidence");
        std::mem::swap(
            &mut evidence.below_minimum_case,
            &mut evidence.above_maximum_case,
        );

        plan.assert_structural_invariants(&program);
    }

    #[test]
    #[should_panic(expected = "a planned compiler operation preserves exact scalar range evidence")]
    fn publication_rejects_scalar_range_corruption_at_the_planning_handoff() {
        let (program, mut plan) = scalar_plan();
        let index = planned_scalar_operation_index(
            &program,
            &plan,
            GenericLIRScalarBoundaryOperation::CSizeFromLaceInt,
        );
        let range = plan.compiler_operations[index]
            .scalar_range
            .as_mut()
            .expect("C.size retains selected-target range evidence");
        range.destination = range.source;

        plan.assert_structural_invariants(&program);
    }

    #[test]
    fn an_external_call_in_a_specialization_dead_arm_does_not_enter_any_inventory() {
        let Some(program) = lower_with_c(
            "import C\n\
             foreign(\"C\", symbol: \"dead_arm_symbol\") unsafe func dead_call(value: C.Int) -> C.Int;\n\
             enum Result<Value, Error> {\n\
                 case Success(Value)\n\
                 case Failure(Error)\n\
             }\n\
             enum Impossible {}\n\
             func classify<Error>(value: Result<Int32, Error>, number: C.Int) -> C.Int {\n\
                 return match value {\n\
                 case .Success(_): number\n\
                 case .Failure(_): unsafe dead_call(number)\n\
                 }\n\
             }\n\
             func use(value: Result<Int32, Impossible>, number: C.Int) -> C.Int {\n\
                 return classify<Impossible>(value, number)\n\
             }\n",
        ) else {
            return;
        };

        let plan = plan_monomorphic_specializations(&program)
            .expect("an impossible generic arm should disappear before external discovery");
        assert!(plan.foreign_functions().is_empty());
        assert!(plan.foreign_symbol_contracts().is_empty());
        assert!(plan.external_callables().is_empty());
    }

    #[test]
    fn reordered_source_groups_resolve_through_stable_destination_identity() {
        let baseline_program = lower(PRUNED_SWITCH_SOURCE);
        let baseline = plan_monomorphic_specializations(&baseline_program)
            .expect("the canonical switch presentation should plan");
        let baseline_dump = crate::dump_monomorphization_plan(&baseline_program, &baseline);

        let mut reordered_program = lower(PRUNED_SWITCH_SOURCE);
        let (_, source_function) = generic_function_named(&reordered_program, "classify");
        let mut reordered_function = source_function.clone();
        let switch = reordered_function
            .blocks
            .iter_mut()
            .find_map(|block| match &mut block.terminator.kind {
                GenericLIRTerminatorKind::SwitchEnum { case_groups, .. } => Some(case_groups),
                _ => None,
            })
            .expect("classify retains one generic enum switch");
        switch.reverse();
        reordered_program.replace_test_function_presentation(reordered_function);

        let reordered = plan_monomorphic_specializations(&reordered_program)
            .expect("planning should resolve groups by identity, not source vector position");
        assert_eq!(
            crate::dump_monomorphization_plan(&reordered_program, &reordered),
            baseline_dump,
            "source-group presentation does not change the normalized planned switch",
        );
    }

    #[test]
    fn publication_rejects_deleted_widened_or_surplus_pruned_cfg_facts() {
        let program = lower(&format!(
            "{PRUNED_SWITCH_SOURCE}\n\
             func use_complete(value: Select<Bool, Int32>) -> Int32 {{\n\
                 return classify<Bool, Int32>(value)\n\
             }}\n"
        ));
        let (_, classify) = generic_function_named(&program, "classify");
        let plan = plan_monomorphic_specializations(&program)
            .expect("both exact classify applications should plan");
        let classify_instances = plan
            .instances
            .iter()
            .enumerate()
            .filter(|(_, instance)| instance.key.template == classify.id())
            .collect::<Vec<_>>();
        let pruned_index = classify_instances
            .iter()
            .min_by_key(|(_, instance)| instance.closure().blocks.len())
            .map(|(index, _)| *index)
            .expect("the impossible application should be planned");
        let complete_index = classify_instances
            .iter()
            .max_by_key(|(_, instance)| instance.closure().blocks.len())
            .map(|(index, _)| *index)
            .expect("the complete application should be planned");
        assert_ne!(pruned_index, complete_index);

        let mut deleted = plan_monomorphic_specializations(&program)
            .expect("the deleted-block corruption starts from a valid plan");
        let deleted_closure = deleted.instances[pruned_index]
            .closure
            .as_mut()
            .expect("the pruned function retains its closed CFG");
        deleted_closure.blocks.pop();
        assert!(catch_unwind(AssertUnwindSafe(|| {
            deleted.assert_structural_invariants(&program)
        }))
        .is_err());

        let mut widened_group = plan_monomorphic_specializations(&program)
            .expect("the widened-group corruption starts from a valid plan");
        let switch = widened_group.instances[pruned_index]
            .closure
            .as_mut()
            .expect("the pruned function retains its closed CFG")
            .blocks
            .iter_mut()
            .find_map(|block| match &mut block.terminator {
                PlannedTerminatorClosure::SwitchEnum(switch) => Some(switch),
                _ => None,
            })
            .expect("the pruned function retains its surviving switch");
        let enumeration = widened_group.enums[switch.enumeration.index].clone();
        let impossible_case = enumeration
            .cases()
            .iter()
            .find(|case| {
                !enumeration
                    .runtime_possible_cases()
                    .contains(&case.source())
            })
            .expect("the exact application has one impossible source case")
            .source();
        switch.case_groups[0].cases.push(impossible_case);
        assert!(catch_unwind(AssertUnwindSafe(|| {
            widened_group.assert_structural_invariants(&program)
        }))
        .is_err());

        let mut erased_groups = plan_monomorphic_specializations(&program)
            .expect("the erased-groups corruption starts from a valid plan");
        let terminator = erased_groups.instances[pruned_index]
            .closure
            .as_mut()
            .expect("the pruned function retains its closed CFG")
            .blocks
            .iter_mut()
            .find_map(|block| {
                matches!(block.terminator, PlannedTerminatorClosure::SwitchEnum(_))
                    .then_some(&mut block.terminator)
            })
            .expect("the inhabited pruned application retains one switch");
        let source = match terminator {
            PlannedTerminatorClosure::SwitchEnum(switch) => switch.source_scrutinee,
            _ => unreachable!("the selected terminator is the retained switch"),
        };
        *terminator = PlannedTerminatorClosure::Unreachable { source };
        assert!(catch_unwind(AssertUnwindSafe(|| {
            erased_groups.assert_structural_invariants(&program)
        }))
        .is_err());

        let mut surplus = plan_monomorphic_specializations(&program)
            .expect("the surplus-block corruption starts from a valid plan");
        let surplus_block = surplus.instances[complete_index]
            .closure()
            .blocks
            .iter()
            .find(|candidate| {
                !surplus.instances[pruned_index]
                    .closure()
                    .blocks
                    .iter()
                    .any(|block| block.source_block == candidate.source_block)
            })
            .expect("the complete application retains a block absent from the pruned CFG")
            .clone();
        let corrupted_blocks = &mut surplus.instances[pruned_index]
            .closure
            .as_mut()
            .expect("the pruned function retains its closed CFG")
            .blocks;
        corrupted_blocks.push(surplus_block);
        corrupted_blocks.sort_by_key(|block| {
            classify
                .blocks()
                .iter()
                .position(|source| source.id() == block.source_block)
                .expect("each corrupted closure block still belongs to classify")
        });
        assert!(catch_unwind(AssertUnwindSafe(|| {
            surplus.assert_structural_invariants(&program)
        }))
        .is_err());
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

    #[test]
    #[should_panic(
        expected = "runtime-possible cases equal the exact source-bounded least-fixed-point result"
    )]
    fn publication_rejects_reordered_application_specific_enum_cases() {
        let program = lower(
            "enum Result<Value, Error> {\n\
                 case Success(Value)\n\
                 case Failure(Error)\n\
             }\n\
             func identity(value: Result<Int32, Bool>) -> Result<Int32, Bool> {\n\
                 return value\n\
             }\n",
        );
        let mut plan = plan_monomorphic_specializations(&program)
            .expect("the exact Result application should plan");
        let result = plan
            .enums
            .iter_mut()
            .find(|enumeration| enumeration.runtime_possible_cases.len() == 2)
            .expect("Result<Int32, Bool> should retain both source cases");

        result.runtime_possible_cases.swap(0, 1);
        plan.assert_structural_invariants(&program);
    }

    #[test]
    #[should_panic(
        expected = "runtime-possible cases equal the exact source-bounded least-fixed-point result"
    )]
    fn publication_rejects_deleted_application_specific_enum_cases() {
        let program = lower(
            "enum Result<Value, Error> {\n\
                 case Success(Value)\n\
                 case Failure(Error)\n\
             }\n\
             func identity(value: Result<Int32, Bool>) -> Result<Int32, Bool> {\n\
                 return value\n\
             }\n",
        );
        let mut plan = plan_monomorphic_specializations(&program)
            .expect("the exact Result application should plan");
        let result = plan
            .enums
            .iter_mut()
            .find(|enumeration| enumeration.runtime_possible_cases.len() == 2)
            .expect("Result<Int32, Bool> should retain both source cases");

        result.runtime_possible_cases.pop();
        plan.assert_structural_invariants(&program);
    }

    #[test]
    fn source_disproved_case_cannot_supply_transitive_inhabitation_evidence() {
        let program = lower(
            "enum Impossible {}\n\
             enum Seed {\n\
                 case Rejected(Impossible)\n\
             }\n\
             struct Box<Value> { let value: Value }\n\
             enum Dependent<Value> {\n\
                 case Widened(Box<Value>)\n\
             }\n\
             func identity(value: Dependent<Seed>) -> Dependent<Seed> {\n\
                 return value\n\
             }\n",
        );
        let mut plan = plan_monomorphic_specializations(&program)
            .expect("the source-disproved dependency graph should have finite metadata");
        let seed_source = program
            .enum_definitions()
            .iter()
            .find(|enumeration| {
                enumeration
                    .cases()
                    .iter()
                    .any(|case| case.name() == "Rejected")
            })
            .expect("the fixture retains the source-disproved Seed case")
            .id();
        let dependent_source = program
            .enum_definitions()
            .iter()
            .find(|enumeration| {
                enumeration
                    .cases()
                    .iter()
                    .any(|case| case.name() == "Widened")
            })
            .expect("the fixture retains the generic dependent case")
            .id();
        let seed = plan
            .enums
            .iter_mut()
            .find(|enumeration| enumeration.key.source == seed_source)
            .expect("Seed metadata should be reserved through Dependent<Seed>");

        // Make the rejected case look locally constructive. The equation must
        // still exclude it by source identity before evidence can flow through
        // Box<Seed> and into the generic Dependent<Seed> application.
        seed.cases
            .as_mut()
            .expect("the planned Seed definition is complete")[0]
            .payload
            .clear();
        let expected =
            expected_runtime_possible_enum_cases(&program, &plan.terms, &plan.enums, &plan.structs);
        let dependent_index = plan
            .enums
            .iter()
            .position(|enumeration| enumeration.key.source == dependent_source)
            .expect("Dependent<Seed> should have one reserved application");

        assert!(
            expected[dependent_index].is_empty(),
            "a source-disproved case must not widen a dependent generic application",
        );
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

    fn lower_with_core(text: &str) -> GenericLIRProgram {
        let fixture = crate::semantic_test_support::StandardCoreModule::parse(
            "specialization-plan-core-unit.lace",
            text,
        );
        let checked = fixture
            .check()
            .expect("the Core specialization-planning fixture should pass semantic checking");
        crate::lower_checked_program(&checked)
            .expect("the Core specialization-planning fixture should lower to generic LIR")
    }

    fn test_span(text: &str) -> Span {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("specialization-plan-readiness.lace", text);
        let source = sources
            .source(source_id)
            .expect("the readiness fixture source should exist");
        source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the complete readiness fixture should form one span")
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
