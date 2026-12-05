//! The sealed, runtime-only control-flow graph consumed by native backends.
//!
//! Generic LIR records symbolic templates and compile-time evidence. The
//! private type-specialization draft temporarily borrows those records while
//! cloning the reachable graph. This module is the publication boundary: it
//! rehomes the executable graph and closed dispatch metadata under fresh
//! owner-qualified identities. Consequently a backend cannot observe binders,
//! substitution frames, unresolved evidence, or compile-time materialization
//! because none of those concepts occur in the public monomorphic vocabulary.
//!
//! Retained nominal products cross this boundary as program-owned definitions
//! rather than anonymous field sequences. A struct, its memberwise constructor,
//! and each stored field have distinct typed identities, while the constructor
//! remains a one-to-one view of the struct instead of allocating a redundant
//! arena. Sealing predeclares every struct identity before closing any field or
//! function type, so forward and nested/transitive nominal references never
//! depend on definition order. Explicit runtime-layout evidence distinguishes
//! executable storage from metadata retained only to type an impossible enum
//! payload. Logical fields include `Unit`; physical layout and zero-sized
//! erasure remain backend-lowering decisions.
//!
//! Structural tuples and fixed Arrays cross the same boundary without acquiring
//! nominal declarations. The program interns every retained logical shape under
//! a compact `Copy` identity. An Array descriptor preserves its concrete
//! nonnegative count and exact element type even when its count is zero.
//! Separate runtime-layout evidence records whether a carrier is needed; a
//! zero-count Array has no physical containment edge to its element. One
//! child-first structural ledger orders mixed tuple/Array dependencies, while
//! construction, projection, count, index checking, element selection, and
//! functional element update retain only their checked logical operands. Index
//! bounds evidence is executable and specialization-complete: a backend either
//! receives one exact in-range index or an obligation to guard the runtime
//! index. Selection and update reuse the checked result, so bounds behavior
//! cannot drift between a read and its writeback. This representation gives
//! backends complete type structure while leaving physical aggregation and
//! zero-sized layout open.
//!
//! Foreign byte regions remain non-first-class after sealing. One dedicated
//! bounds instruction carries either a closed literal proof or an explicit
//! runtime-guard obligation, and one dedicated foreign-call operand ties that
//! proof to an exact read-only Array, read-only String, or mutable Array source
//! plus its bounds operands. Mutable arguments contribute whole-Array
//! normal-return values to the call's hidden outcome; String retains only its
//! immutable descriptor value. No pointer, address, or region-typed SSA value
//! enters this representation; those are backend adapter concerns. Validation
//! proves source kind and type, literal-evidence identity, one-to-one proof
//! consumption, and non-overlapping mutable sources before this public graph
//! can reach native lowering.
//!
//! The authenticated `Core.Byte` scalar crosses as a closed logical runtime
//! type whose integer constants are sealed to the exact inclusive range
//! `0...255`. It remains target-independent ordinary Lace identity with no C
//! carrier or foreign ABI admission; choosing its physical representation is a
//! backend-private decision.
//!
//! `Core.String` likewise crosses as a distinct ordinary leaf rather than a
//! pointer type. Literal instructions retain exact immutable UTF-8 bytes plus
//! an explicit count, and observations retain either an exact proven index or
//! a runtime-guard obligation. Calls, CFG edges, and aggregate containment use
//! that same by-value type; no terminator, address identity, or foreign
//! projection is published.
//!
//! Reachable enums cross as complete nominal definitions with owner-qualified
//! case and payload-slot identities. The complete source inventory remains
//! distinct from the cases that can occur at runtime. Case construction
//! preserves exact slot/value pairs, and exhaustive switches retain complete
//! disjoint groups of runtime-possible cases and typed destinations under the
//! sealed owner.
//! Empty-enum paths retain their dominating uninhabited source value in an
//! explicit unreachable terminator. Each retained enum also says whether
//! reachable runtime use requires its carrier. This logical boundary chooses no
//! tag number, width, or payload storage; a native backend makes those
//! representation decisions only for definitions carrying that explicit
//! evidence.
//! Authenticated unconditional failure is sealed independently from that
//! uninhabited-value path. Its exact nullary kernel call produces logical
//! `Unit`, and an immediately following `Trap` terminator records that control
//! cannot continue. Final validation proves this adjacency so a backend never
//! has to infer trap authority from spelling or from an inhabited result type.
//!
//! A function's control flow is identified independently from how its blocks
//! happen to be ordered for presentation. Each block identity combines the
//! exact monomorphic function with the stable index of its specialized source
//! block. Branches name those identities directly, and block parameters pair
//! with the ordered value-or-payload operands on each incoming edge. Sealing
//! predeclares all block and value identities before it translates any body, so
//! forward edges, backedges, and reordered block vectors all use the same exact
//! mapping.
//!
//! A direct-`inout` parameter still crosses this boundary as an ordinary entry
//! SSA value. Its retained mode explains why the function's internal result may
//! be a tuple distinct from its source-visible logical result: the remaining
//! tuple elements carry final parameter values back to the caller in source
//! order. Calls and writebacks are therefore completely explicit value
//! operations before native lowering, without a promised address or pointer.
//!
//! Target-owned values retain their logical C or POSIX identity in this graph.
//! The program owns the exact target description selected before semantic
//! checking, and validation consults that one authority for integer ranges and
//! ABI layouts instead of copying physical facts into types or inferring them
//! from Rust. Integers therefore name their exact carrier, while opaque C
//! pointers retain the distinction between `C.RawPtr` and every closed
//! `C.Ptr<...>` application chain. Pointer types record only logical structure;
//! pointee access and physical representation remain backend concerns.

use std::collections::HashMap;
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicU64, Ordering};

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_sema::{EnvironmentModuleRole, ForeignByteRegionKind};
use lace_source::Span;
use lace_target::{ABIIntegerLayout, ABIPointerLayout, TargetDescription};

use crate::specialization_plan_dump::format_witness;
use crate::type_specialization::{
    materialize_type_specializations, TypeSpecializationDraft, TypeSpecializedArrayBoundsEvidence,
    TypeSpecializedBlock, TypeSpecializedBlockID, TypeSpecializedBranchDestination,
    TypeSpecializedCallable, TypeSpecializedCompilerOperation, TypeSpecializedEnumCaseID,
    TypeSpecializedEnumDefinition, TypeSpecializedEnumID, TypeSpecializedEnumPayloadSlotID,
    TypeSpecializedExternalCallable, TypeSpecializedFieldID, TypeSpecializedForeignFunction,
    TypeSpecializedFunction, TypeSpecializedFunctionID, TypeSpecializedIncomingOperand,
    TypeSpecializedInstruction, TypeSpecializedInstructionKind, TypeSpecializedStructConstructorID,
    TypeSpecializedStructDefinition, TypeSpecializedStructID, TypeSpecializedTerminator,
    TypeSpecializedTerminatorKind, TypeSpecializedType, TypeSpecializedValueID,
};
use crate::{
    plan_monomorphic_specializations, CanonicalSpecializationTermID,
    CanonicalSpecializationTermKind, CanonicalSpecializationValue, GenericLIRBuiltinType,
    GenericLIRProgram, GenericLIRScalarBoundaryOutcomeEvidence,
    GenericLIRScalarBoundaryRangeEvidence, GenericLIRScalarIntegerDomain,
    GenericLIRStoredFieldMutability, GenericLIRTargetCarrier, LIRCallAuthorization,
    LIRCallableEffects, LIRForeignABICompatibilitySignature, LIRForeignABILoweringSignature,
    LIRForeignSymbolName, LIRParameterPassingMode, LIRStaticUTF8Value, LIRStringBoundsEvidence,
    MonomorphizationError, PlannedFunctionOrigin,
};

mod kernel_runtime_readiness;
#[cfg(test)]
mod sealing_contract;
mod validation;

use kernel_runtime_readiness::validate_kernel_runtime_readiness;

static NEXT_MONOMORPHIC_PROGRAM_ID: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct MonomorphicLIRProgramID(u64);

macro_rules! define_external_program_id {
    ($(#[$attribute:meta])* $name:ident) => {
        $(#[$attribute])*
        #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
        pub struct $name {
            owner: MonomorphicLIRProgramID,
            index: usize,
        }

        impl $name {
            const fn new(owner: MonomorphicLIRProgramID, index: usize) -> Self {
                Self { owner, index }
            }

            /// Returns the stable arena position within the owning program.
            pub const fn index(self) -> usize {
                self.index
            }
        }
    };
}

define_external_program_id!(
    /// Identifies one reachable bodyless foreign function in a sealed program.
    MonomorphicLIRForeignFunctionID
);
define_external_program_id!(
    /// Identifies one reachable authenticated compiler operation in a sealed program.
    MonomorphicLIRCompilerOperationID
);
define_external_program_id!(
    /// Identifies one canonical exact-symbol contract in a sealed program.
    MonomorphicLIRForeignSymbolContractID
);

/// A function identity that resolves only in its owning monomorphic program.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRFunctionID {
    owner: MonomorphicLIRProgramID,
    index: usize,
}

impl MonomorphicLIRFunctionID {
    const fn new(owner: MonomorphicLIRProgramID, index: usize) -> Self {
        Self { owner, index }
    }
}

/// Identifies one reachable nominal enum in a sealed program.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIREnumID {
    owner: MonomorphicLIRProgramID,
    index: usize,
}

impl MonomorphicLIREnumID {
    const fn new(owner: MonomorphicLIRProgramID, index: usize) -> Self {
        Self { owner, index }
    }

    /// Returns the stable enum arena position within the owning program.
    pub const fn index(self) -> usize {
        self.index
    }
}

/// Identifies one case by nominal owner and source ordinal.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIREnumCaseID {
    enumeration: MonomorphicLIREnumID,
    ordinal: usize,
}

/// Identifies one payload position by exact sealed case and source ordinal.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIREnumPayloadSlotID {
    case: MonomorphicLIREnumCaseID,
    ordinal: usize,
}

impl MonomorphicLIREnumPayloadSlotID {
    const fn new(case: MonomorphicLIREnumCaseID, ordinal: usize) -> Self {
        Self { case, ordinal }
    }

    /// Returns the exact sealed case that owns this slot.
    pub const fn case(self) -> MonomorphicLIREnumCaseID {
        self.case
    }

    /// Returns the declaration position within the owning case payload.
    pub const fn ordinal(self) -> usize {
        self.ordinal
    }
}

impl MonomorphicLIREnumCaseID {
    const fn new(enumeration: MonomorphicLIREnumID, ordinal: usize) -> Self {
        Self {
            enumeration,
            ordinal,
        }
    }

    /// Returns the exact nominal enum that owns this case.
    pub const fn enumeration(self) -> MonomorphicLIREnumID {
        self.enumeration
    }

    /// Returns the case's source declaration ordinal.
    pub const fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// Identifies one reachable nominal struct instance in a sealed program.
///
/// The index is stable only inside the exact program owner. Equal-shaped
/// definitions deliberately receive different identities.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRStructID {
    owner: MonomorphicLIRProgramID,
    index: usize,
}

impl MonomorphicLIRStructID {
    const fn new(owner: MonomorphicLIRProgramID, index: usize) -> Self {
        Self { owner, index }
    }

    /// Returns the stable arena position within the owning program.
    pub const fn index(self) -> usize {
        self.index
    }
}

/// Identifies one canonical nonempty structural tuple shape.
///
/// Equal ordered element types share one program-owned identity. Unlike a
/// nominal struct identity, this handle denotes structure alone and carries no
/// declaration, field names, constructor identity, or layout promise.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRTupleID {
    owner: MonomorphicLIRProgramID,
    index: usize,
}

impl MonomorphicLIRTupleID {
    const fn new(owner: MonomorphicLIRProgramID, index: usize) -> Self {
        Self { owner, index }
    }

    /// Returns the stable arena position within the owning program.
    pub const fn index(self) -> usize {
        self.index
    }
}

/// Identifies one canonical compact fixed-array shape.
///
/// Equal closed `(N, T)` pairs share one program-owned identity. The handle
/// denotes logical structure only; its descriptor separately records whether
/// this occurrence requires a physical runtime carrier.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRArrayID {
    owner: MonomorphicLIRProgramID,
    index: usize,
}

impl MonomorphicLIRArrayID {
    const fn new(owner: MonomorphicLIRProgramID, index: usize) -> Self {
        Self { owner, index }
    }

    /// Returns the stable Array-arena position within the owning program.
    pub const fn index(self) -> usize {
        self.index
    }
}

/// One tuple or Array identity in logical child-before-parent order.
///
/// Kind-local arenas preserve focused descriptor APIs. This combined ledger is
/// the authoritative descriptor order for mixed structural nesting. A
/// zero-count Array may retain an element descriptor without making that child
/// a physical-layout dependency.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MonomorphicLIRStructuralType {
    Tuple(MonomorphicLIRTupleID),
    Array(MonomorphicLIRArrayID),
}

/// The memberwise constructor associated with one exact nominal struct.
///
/// Constructors form a typed identity namespace because construction and type
/// identity are different semantic roles. The identity is nevertheless
/// derived one-to-one from its struct: no second arena can drift out of sync.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRStructConstructorID {
    structure: MonomorphicLIRStructID,
}

impl MonomorphicLIRStructConstructorID {
    const fn new(structure: MonomorphicLIRStructID) -> Self {
        Self { structure }
    }

    /// Returns the nominal result type constructed by this identity.
    pub const fn structure(self) -> MonomorphicLIRStructID {
        self.structure
    }
}

/// Identifies one stored field by nominal owner and declaration ordinal.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRFieldID {
    structure: MonomorphicLIRStructID,
    ordinal: usize,
}

impl MonomorphicLIRFieldID {
    const fn new(structure: MonomorphicLIRStructID, ordinal: usize) -> Self {
        Self { structure, ordinal }
    }

    /// Returns the exact nominal definition that owns this field.
    pub const fn structure(self) -> MonomorphicLIRStructID {
        self.structure
    }

    /// Returns the field's declaration position within its owner.
    pub const fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// An SSA value identity scoped to one exact monomorphic function instance.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRValueID {
    function: MonomorphicLIRFunctionID,
    index: usize,
}

impl MonomorphicLIRValueID {
    const fn new(function: MonomorphicLIRFunctionID, index: usize) -> Self {
        Self { function, index }
    }

    /// Returns the exact monomorphic function that owns this SSA value.
    pub const fn function(self) -> MonomorphicLIRFunctionID {
        self.function
    }

    /// Returns the value's stable arena index within its owning function.
    pub const fn index(self) -> usize {
        self.index
    }
}

/// A basic-block identity scoped to one exact monomorphic function instance.
///
/// The index preserves the corresponding type-specialized block's stable
/// source index. It does not describe the block's position in the function's
/// presentation vector.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRBlockID {
    function: MonomorphicLIRFunctionID,
    index: usize,
}

impl MonomorphicLIRBlockID {
    const fn new(function: MonomorphicLIRFunctionID, index: usize) -> Self {
        Self { function, index }
    }

    /// Returns the exact monomorphic function that owns this basic block.
    pub const fn function(self) -> MonomorphicLIRFunctionID {
        self.function
    }

    /// Returns the block's stable source index within its owning function.
    pub const fn index(self) -> usize {
        self.index
    }
}

/// One canonical exact-symbol contract retained for reachable foreign code.
///
/// The record is separate from logical foreign declarations because several
/// compatible Lace declarations may intentionally name the same external
/// entity. Its ID gives later native lowering one declaration-sharing key
/// without merging those distinct logical callables.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonomorphicLIRForeignSymbolContract {
    id: MonomorphicLIRForeignSymbolContractID,
    pub(crate) symbol: LIRForeignSymbolName,
    target_description: TargetDescription,
    calling_convention: lace_target::ForeignCallingConvention,
    compatibility_signature: LIRForeignABICompatibilitySignature,
}

impl MonomorphicLIRForeignSymbolContract {
    /// Returns this contract's program-owned canonical identity.
    pub const fn id(&self) -> MonomorphicLIRForeignSymbolContractID {
        self.id
    }

    /// Returns the exact decoded bytes identifying the external entity.
    pub const fn symbol(&self) -> &LIRForeignSymbolName {
        &self.symbol
    }

    /// Returns the target under which the ABI contract was checked.
    pub const fn target_description(&self) -> TargetDescription {
        self.target_description
    }

    /// Returns the exact target-supported calling convention.
    pub const fn calling_convention(&self) -> lace_target::ForeignCallingConvention {
        self.calling_convention
    }

    /// Returns the ordinal-free ABI shape shared by compatible declarations.
    pub const fn compatibility_signature(&self) -> &LIRForeignABICompatibilitySignature {
        &self.compatibility_signature
    }
}

/// Source provenance connecting one logical foreign function to its symbol.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonomorphicLIRForeignLinkage {
    pub(crate) symbol_contract: MonomorphicLIRForeignSymbolContractID,
    clause_span: Span,
    calling_convention_span: Span,
    symbol_span: Span,
}

impl MonomorphicLIRForeignLinkage {
    /// Returns the canonical same-program symbol contract used by this declaration.
    pub const fn symbol_contract(&self) -> MonomorphicLIRForeignSymbolContractID {
        self.symbol_contract
    }

    /// Returns the complete source linkage-clause extent.
    pub const fn clause_span(&self) -> Span {
        self.clause_span
    }

    /// Returns the literal that selected the calling convention.
    pub const fn calling_convention_span(&self) -> Span {
        self.calling_convention_span
    }

    /// Returns the literal that supplied the external symbol.
    pub const fn symbol_span(&self) -> Span {
        self.symbol_span
    }
}

/// One logical parameter in a sealed foreign callable signature.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonomorphicLIRForeignFunctionSignatureParameter {
    external_label: Option<String>,
    type_: MonomorphicLIRForeignParameterType,
}

impl MonomorphicLIRForeignFunctionSignatureParameter {
    /// Returns the exact external call label, or `None` for an unlabeled slot.
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the closed logical type; direct Unit has not been erased here.
    pub const fn type_(&self) -> MonomorphicLIRForeignParameterType {
        self.type_
    }
}

/// Closed logical category of one foreign parameter.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRForeignParameterType {
    /// One ordinary monomorphic Lace value.
    Value(MonomorphicLIRType),
    /// One call-scoped byte-region capability.
    ByteRegion(ForeignByteRegionKind),
}

impl MonomorphicLIRForeignParameterType {
    /// Returns the ordinary runtime type, or `None` for a region capability.
    pub const fn value_type(self) -> Option<MonomorphicLIRType> {
        match self {
            Self::Value(type_) => Some(type_),
            Self::ByteRegion(_) => None,
        }
    }
}

/// The complete logical callable contract of one foreign function.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonomorphicLIRForeignFunctionSignature {
    parameters: Box<[MonomorphicLIRForeignFunctionSignatureParameter]>,
    effects: LIRCallableEffects,
    result_type: MonomorphicLIRType,
}

impl MonomorphicLIRForeignFunctionSignature {
    /// Returns logical parameters in declaration order, including Unit slots.
    pub fn parameters(&self) -> &[MonomorphicLIRForeignFunctionSignatureParameter] {
        &self.parameters
    }

    /// Returns the checked invocation effects.
    pub const fn effects(&self) -> LIRCallableEffects {
        self.effects
    }

    /// Returns the closed logical result type.
    pub const fn result_type(&self) -> MonomorphicLIRType {
        self.result_type
    }
}

/// Complete source metadata for one logical foreign-function parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonomorphicLIRForeignFunctionParameter {
    logical_ordinal: usize,
    external_label: Option<String>,
    internal_name: String,
    span: Span,
    external_label_span: Option<Span>,
    internal_name_span: Span,
    type_span: Span,
    type_: MonomorphicLIRForeignParameterType,
}

impl MonomorphicLIRForeignFunctionParameter {
    /// Returns this parameter's logical declaration position.
    pub const fn logical_ordinal(&self) -> usize {
        self.logical_ordinal
    }

    /// Returns the exact external label, including keyword-shaped labels.
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the declaration-local binding spelling.
    pub fn internal_name(&self) -> &str {
        &self.internal_name
    }

    /// Returns the complete source extent of this parameter.
    pub const fn span(&self) -> Span {
        self.span
    }

    /// Returns the source extent of the written external label, when present.
    pub const fn external_label_span(&self) -> Option<Span> {
        self.external_label_span
    }

    /// Returns the source extent of the declaration-local name.
    pub const fn internal_name_span(&self) -> Span {
        self.internal_name_span
    }

    /// Returns the source extent of the required type annotation.
    pub const fn type_span(&self) -> Span {
        self.type_span
    }

    /// Returns the closed logical parameter type.
    pub const fn type_(&self) -> MonomorphicLIRForeignParameterType {
        self.type_
    }
}

/// One reachable foreign declaration with no Lace body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonomorphicLIRForeignFunction {
    id: MonomorphicLIRForeignFunctionID,
    display_name: String,
    code_block_index: usize,
    declaration_span: Span,
    name_span: Span,
    signature_span: Span,
    terminator_span: Span,
    parameters: Box<[MonomorphicLIRForeignFunctionParameter]>,
    signature: MonomorphicLIRForeignFunctionSignature,
    linkage: MonomorphicLIRForeignLinkage,
    pub(crate) abi_lowering_signature: LIRForeignABILoweringSignature,
}

impl MonomorphicLIRForeignFunction {
    /// Returns this declaration's program-owned callable identity.
    pub const fn id(&self) -> MonomorphicLIRForeignFunctionID {
        self.id
    }

    /// Returns the Lace binding name used for diagnostics and dumps.
    pub fn display_name(&self) -> &str {
        &self.display_name
    }

    /// Returns the source document's code-block index.
    pub const fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the complete foreign declaration source extent.
    pub const fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// Returns the source extent of the Lace declaration name.
    pub const fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the source extent of the logical callable signature.
    pub const fn signature_span(&self) -> Span {
        self.signature_span
    }

    /// Returns the source extent of the required bodyless terminator.
    pub const fn terminator_span(&self) -> Span {
        self.terminator_span
    }

    /// Returns complete source parameter metadata in declaration order.
    pub fn parameters(&self) -> &[MonomorphicLIRForeignFunctionParameter] {
        &self.parameters
    }

    /// Returns the closed logical signature, before ABI Unit erasure.
    pub const fn signature(&self) -> &MonomorphicLIRForeignFunctionSignature {
        &self.signature
    }

    /// Returns exact symbol linkage and source provenance.
    pub const fn linkage(&self) -> &MonomorphicLIRForeignLinkage {
        &self.linkage
    }

    /// Returns the ordinal-bearing ABI lowering view.
    pub const fn abi_lowering_signature(&self) -> &LIRForeignABILoweringSignature {
        &self.abi_lowering_signature
    }
}

/// Authenticated compiler identity of one bodyless compiler-provided operation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MonomorphicLIRCompilerOperationKind {
    /// An operation authenticated by one selected target component.
    Target(MonomorphicLIRTargetOperationKind),
    /// One explicit integer scalar crossing.
    ScalarBoundary(MonomorphicLIRScalarBoundaryOperation),
}

impl MonomorphicLIRCompilerOperationKind {
    /// Returns the trusted environment component that owns this operation.
    pub const fn environment_module_role(self) -> EnvironmentModuleRole {
        match self {
            Self::Target(operation) => operation.environment_module_role(),
            Self::ScalarBoundary(operation) => operation.environment_module_role(),
        }
    }

    /// Returns the stable reader-facing spelling of this authenticated kind.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::Target(operation) => operation.qualified_name(),
            Self::ScalarBoundary(operation) => operation.qualified_name(),
        }
    }
}

/// Closed target-family operation inside a sealed compiler operation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MonomorphicLIRTargetOperationKind {
    /// Equality over the selected target's C `int` carrier.
    CEqual,
}

impl MonomorphicLIRTargetOperationKind {
    /// Returns the trusted environment component that owns this operation.
    pub const fn environment_module_role(self) -> EnvironmentModuleRole {
        match self {
            Self::CEqual => EnvironmentModuleRole::C,
        }
    }

    /// Returns the stable reader-facing spelling of this authenticated kind.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::CEqual => "C.equal",
        }
    }
}

/// Exact integer crossing preserved after type specialization.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MonomorphicLIRScalarBoundaryOperation {
    /// Total `Core.Byte` observation as `Int32`.
    CoreInt32FromByte,
    /// Checked `Core.Byte` construction from `Int32`.
    CoreByteFromInt32,
    /// Checked `Int32` construction from Lace `Int`.
    CoreInt32FromLaceInt,
    /// Checked `C.Int` construction from Lace `Int`.
    CIntFromLaceInt,
    /// Checked Lace `Int` construction from `C.Int`.
    CLaceIntFromCInt,
    /// Checked `C.Size` construction from Lace `Int`.
    CSizeFromLaceInt,
    /// Checked Lace `Int` construction from `C.Size`.
    CLaceIntFromCSize,
    /// Checked `POSIX.SSize` construction from Lace `Int`.
    POSIXSSizeFromLaceInt,
    /// Checked Lace `Int` construction from `POSIX.SSize`.
    POSIXLaceIntFromSSize,
}

/// Exact sealed enum constructors used to build checked conversion results.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRScalarBoundaryOutcomeEvidence {
    result_enum: MonomorphicLIREnumID,
    success_case: MonomorphicLIREnumCaseID,
    success_payload: MonomorphicLIREnumPayloadSlotID,
    failure_case: MonomorphicLIREnumCaseID,
    failure_payload: MonomorphicLIREnumPayloadSlotID,
    integer_conversion_error_enum: MonomorphicLIREnumID,
    below_minimum_case: MonomorphicLIREnumCaseID,
    above_maximum_case: MonomorphicLIREnumCaseID,
}

impl MonomorphicLIRScalarBoundaryOutcomeEvidence {
    /// Returns the exact sealed `Core.Result` enum application.
    pub const fn result_enum(self) -> MonomorphicLIREnumID {
        self.result_enum
    }

    /// Returns the exact `Success` case in [`Self::result_enum`].
    pub const fn success_case(self) -> MonomorphicLIREnumCaseID {
        self.success_case
    }

    /// Returns the destination-valued `Success` payload slot.
    pub const fn success_payload(self) -> MonomorphicLIREnumPayloadSlotID {
        self.success_payload
    }

    /// Returns the exact `Failure` case in [`Self::result_enum`].
    pub const fn failure_case(self) -> MonomorphicLIREnumCaseID {
        self.failure_case
    }

    /// Returns the error-valued `Failure` payload slot.
    pub const fn failure_payload(self) -> MonomorphicLIREnumPayloadSlotID {
        self.failure_payload
    }

    /// Returns the exact sealed `Core.IntegerConversionError` enum.
    pub const fn integer_conversion_error_enum(self) -> MonomorphicLIREnumID {
        self.integer_conversion_error_enum
    }

    /// Returns the exact below-minimum error case.
    pub const fn below_minimum_case(self) -> MonomorphicLIREnumCaseID {
        self.below_minimum_case
    }

    /// Returns the exact above-maximum error case.
    pub const fn above_maximum_case(self) -> MonomorphicLIREnumCaseID {
        self.above_maximum_case
    }
}

/// Sealed scalar domain selected by semantic target evidence.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MonomorphicLIRScalarIntegerDomain {
    /// Core's target-independent unsigned octet.
    Byte,
    /// Lace's target-independent signed 32-bit integer.
    Int32,
    /// The selected target's ordinary Lace signed integer.
    LaceInt(lace_target::LaceIntegerLayout),
    /// One selected target ABI integer carrier.
    Target {
        /// Logical target-carrier identity.
        carrier: MonomorphicLIRTargetIntegerType,
        /// Selected ABI range and alignment facts.
        layout: lace_target::ABIIntegerLayout,
    },
}

/// Exact source and destination range evidence sealed for native lowering.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRScalarBoundaryRangeEvidence {
    source: MonomorphicLIRScalarIntegerDomain,
    destination: MonomorphicLIRScalarIntegerDomain,
}

impl MonomorphicLIRScalarBoundaryRangeEvidence {
    /// Returns the exact source domain.
    pub const fn source(self) -> MonomorphicLIRScalarIntegerDomain {
        self.source
    }

    /// Returns the exact destination domain.
    pub const fn destination(self) -> MonomorphicLIRScalarIntegerDomain {
        self.destination
    }
}

impl MonomorphicLIRScalarBoundaryOperation {
    /// Returns the authenticated component that owns this operation.
    pub const fn environment_module_role(self) -> EnvironmentModuleRole {
        match self {
            Self::CoreInt32FromByte | Self::CoreByteFromInt32 | Self::CoreInt32FromLaceInt => {
                EnvironmentModuleRole::Core
            }
            Self::CIntFromLaceInt
            | Self::CLaceIntFromCInt
            | Self::CSizeFromLaceInt
            | Self::CLaceIntFromCSize => EnvironmentModuleRole::C,
            Self::POSIXSSizeFromLaceInt | Self::POSIXLaceIntFromSSize => {
                EnvironmentModuleRole::POSIX
            }
        }
    }

    /// Returns the unambiguous source-facing operation spelling.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::CoreInt32FromByte => "Core.int32",
            Self::CoreByteFromInt32 => "Core.byte",
            Self::CoreInt32FromLaceInt => "Core.checked_int32",
            Self::CIntFromLaceInt => "C.int",
            Self::CLaceIntFromCInt | Self::CLaceIntFromCSize => "C.lace_int",
            Self::CSizeFromLaceInt => "C.size",
            Self::POSIXSSizeFromLaceInt => "POSIX.ssize",
            Self::POSIXLaceIntFromSSize => "POSIX.lace_int",
        }
    }

    /// Derives this phase's exact range pair from identity and retained target facts.
    pub(crate) fn expected_range(
        self,
        target: TargetDescription,
    ) -> MonomorphicLIRScalarBoundaryRangeEvidence {
        let lace_int = || {
            MonomorphicLIRScalarIntegerDomain::LaceInt(
                target
                    .lace_data_layout()
                    .expect("executable scalar boundaries require Lace target layout")
                    .int(),
            )
        };
        let carrier = |carrier| {
            let layout = match carrier {
                MonomorphicLIRTargetIntegerType::CInt => target
                    .c_abi()
                    .expect("C scalar boundaries require the selected C ABI")
                    .int(),
                MonomorphicLIRTargetIntegerType::CSize => target
                    .c_abi()
                    .expect("C scalar boundaries require the selected C ABI")
                    .size(),
                MonomorphicLIRTargetIntegerType::POSIXSSize => target
                    .posix_abi()
                    .expect("POSIX scalar boundaries require the selected POSIX ABI")
                    .ssize(),
            };
            MonomorphicLIRScalarIntegerDomain::Target { carrier, layout }
        };
        let (source, destination) = match self {
            Self::CoreInt32FromByte => (
                MonomorphicLIRScalarIntegerDomain::Byte,
                MonomorphicLIRScalarIntegerDomain::Int32,
            ),
            Self::CoreByteFromInt32 => (
                MonomorphicLIRScalarIntegerDomain::Int32,
                MonomorphicLIRScalarIntegerDomain::Byte,
            ),
            Self::CoreInt32FromLaceInt => (lace_int(), MonomorphicLIRScalarIntegerDomain::Int32),
            Self::CIntFromLaceInt => (lace_int(), carrier(MonomorphicLIRTargetIntegerType::CInt)),
            Self::CLaceIntFromCInt => (carrier(MonomorphicLIRTargetIntegerType::CInt), lace_int()),
            Self::CSizeFromLaceInt => (lace_int(), carrier(MonomorphicLIRTargetIntegerType::CSize)),
            Self::CLaceIntFromCSize => {
                (carrier(MonomorphicLIRTargetIntegerType::CSize), lace_int())
            }
            Self::POSIXSSizeFromLaceInt => (
                lace_int(),
                carrier(MonomorphicLIRTargetIntegerType::POSIXSSize),
            ),
            Self::POSIXLaceIntFromSSize => (
                carrier(MonomorphicLIRTargetIntegerType::POSIXSSize),
                lace_int(),
            ),
        };
        MonomorphicLIRScalarBoundaryRangeEvidence {
            source,
            destination,
        }
    }
}

/// One labeled logical parameter of an authenticated compiler operation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonomorphicLIRCompilerOperationParameter {
    external_label: Option<String>,
    type_: MonomorphicLIRType,
}

impl MonomorphicLIRCompilerOperationParameter {
    /// Returns the exact call-site label, or `None` for an unlabeled slot.
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the closed logical parameter type.
    pub const fn type_(&self) -> MonomorphicLIRType {
        self.type_
    }
}

/// One reachable authenticated compiler operation with no Lace body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonomorphicLIRCompilerOperation {
    id: MonomorphicLIRCompilerOperationID,
    environment_module_role: EnvironmentModuleRole,
    kind: MonomorphicLIRCompilerOperationKind,
    declaration_span: Span,
    name_span: Span,
    signature_span: Span,
    parameters: Vec<MonomorphicLIRCompilerOperationParameter>,
    pub(crate) effects: LIRCallableEffects,
    result_type: MonomorphicLIRType,
    scalar_outcome: Option<MonomorphicLIRScalarBoundaryOutcomeEvidence>,
    scalar_range: Option<MonomorphicLIRScalarBoundaryRangeEvidence>,
}

impl MonomorphicLIRCompilerOperation {
    /// Returns this operation's program-owned callable identity.
    pub const fn id(&self) -> MonomorphicLIRCompilerOperationID {
        self.id
    }

    /// Returns the trusted environment component that supplied the operation.
    pub const fn environment_module_role(&self) -> EnvironmentModuleRole {
        self.environment_module_role
    }

    /// Returns the authenticated compiler identity used for native dispatch.
    pub const fn kind(&self) -> MonomorphicLIRCompilerOperationKind {
        self.kind
    }

    /// Returns the complete authenticated declaration source extent.
    pub const fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// Returns the source extent of the compiler operation's declared name.
    pub const fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the source extent of the written callable signature.
    pub const fn signature_span(&self) -> Span {
        self.signature_span
    }

    /// Returns logical parameters in declaration order.
    pub fn parameters(&self) -> &[MonomorphicLIRCompilerOperationParameter] {
        &self.parameters
    }

    /// Returns the authenticated callable effects.
    pub const fn effects(&self) -> LIRCallableEffects {
        self.effects
    }

    /// Returns the closed logical result type.
    pub const fn result_type(&self) -> MonomorphicLIRType {
        self.result_type
    }

    /// Returns exact sealed constructors for a checked scalar conversion result.
    ///
    /// Only checked scalar boundaries carry this evidence. Total scalar
    /// observations and target-family operations return `None`.
    pub const fn scalar_outcome(&self) -> Option<MonomorphicLIRScalarBoundaryOutcomeEvidence> {
        self.scalar_outcome
    }

    /// Returns exact selected-target range evidence for a scalar boundary.
    ///
    /// Every scalar boundary, including a total observation, carries this
    /// evidence. Target-family operations return `None`.
    pub const fn scalar_range(&self) -> Option<MonomorphicLIRScalarBoundaryRangeEvidence> {
        self.scalar_range
    }
}

/// One external callable in deterministic first-reachability order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRExternalCallable {
    /// A bodyless foreign function declaration.
    ForeignFunction(MonomorphicLIRForeignFunctionID),
    /// An authenticated compiler-provided operation.
    CompilerOperation(MonomorphicLIRCompilerOperationID),
}

/// A complete runtime-only program produced atomically by monomorphization.
#[derive(Debug)]
pub struct MonomorphicLIRProgram {
    id: MonomorphicLIRProgramID,
    target_description: TargetDescription,
    roots: Vec<MonomorphicLIRFunctionID>,
    tuple_types: Vec<MonomorphicLIRTupleType>,
    array_types: Vec<MonomorphicLIRArrayType>,
    structural_types: Vec<MonomorphicLIRStructuralType>,
    enum_definitions: Vec<MonomorphicLIREnumDefinition>,
    struct_definitions: Vec<MonomorphicLIRStructDefinition>,
    pub(crate) foreign_symbol_contracts: Vec<MonomorphicLIRForeignSymbolContract>,
    pub(crate) foreign_functions: Vec<MonomorphicLIRForeignFunction>,
    pub(crate) compiler_operations: Vec<MonomorphicLIRCompilerOperation>,
    reachable_external_callables: Vec<MonomorphicLIRExternalCallable>,
    functions: Vec<MonomorphicLIRFunction>,
}

impl MonomorphicLIRProgram {
    /// Returns the exact target evidence selected before semantic checking.
    ///
    /// Logical target-owned types refer back to this single program-level
    /// authority for ABI facts instead of copying layouts into each type.
    pub const fn target_description(&self) -> TargetDescription {
        self.target_description
    }

    /// Returns canonical exact-symbol contracts in first-reachability order.
    pub fn reachable_foreign_symbol_contracts(&self) -> &[MonomorphicLIRForeignSymbolContract] {
        &self.foreign_symbol_contracts
    }

    /// Resolves a canonical symbol contract only in this exact program.
    pub fn foreign_symbol_contract(
        &self,
        id: MonomorphicLIRForeignSymbolContractID,
    ) -> Option<&MonomorphicLIRForeignSymbolContract> {
        (id.owner == self.id)
            .then(|| self.foreign_symbol_contracts.get(id.index))
            .flatten()
            .filter(|contract| contract.id == id)
    }

    /// Returns reachable foreign declarations in first-reachability order.
    pub fn foreign_functions(&self) -> &[MonomorphicLIRForeignFunction] {
        &self.foreign_functions
    }

    /// Resolves a foreign callable only in this exact program.
    pub fn foreign_function(
        &self,
        id: MonomorphicLIRForeignFunctionID,
    ) -> Option<&MonomorphicLIRForeignFunction> {
        (id.owner == self.id)
            .then(|| self.foreign_functions.get(id.index))
            .flatten()
            .filter(|foreign| foreign.id == id)
    }

    /// Returns reachable compiler operations in first-reachability order.
    pub fn compiler_operations(&self) -> &[MonomorphicLIRCompilerOperation] {
        &self.compiler_operations
    }

    /// Resolves an authenticated compiler operation only in this exact program.
    pub fn compiler_operation(
        &self,
        id: MonomorphicLIRCompilerOperationID,
    ) -> Option<&MonomorphicLIRCompilerOperation> {
        (id.owner == self.id)
            .then(|| self.compiler_operations.get(id.index))
            .flatten()
            .filter(|operation| operation.id == id)
    }

    /// Returns all external callables in deterministic first-discovery order.
    pub fn reachable_external_callables(&self) -> &[MonomorphicLIRExternalCallable] {
        &self.reachable_external_callables
    }

    /// Resolves the selected ABI layout for one sealed target integer.
    pub(crate) fn target_integer_layout(
        &self,
        type_: MonomorphicLIRTargetIntegerType,
    ) -> Option<ABIIntegerLayout> {
        match type_ {
            MonomorphicLIRTargetIntegerType::CInt => {
                self.target_description.c_abi().map(|abi| abi.int())
            }
            MonomorphicLIRTargetIntegerType::CSize => {
                self.target_description.c_abi().map(|abi| abi.size())
            }
            MonomorphicLIRTargetIntegerType::POSIXSSize => {
                self.target_description.posix_abi().map(|abi| abi.ssize())
            }
        }
    }

    /// Resolves the selected ABI layout for one sealed target pointer.
    ///
    /// A `C.Ptr` chain is structurally valid only when its base carrier remains
    /// available in the same description. The base type never changes the
    /// pointer transport layout, but checking it here proves the complete
    /// logical type still belongs to this program's selected target rather than
    /// merely observing that some C pointer layout exists.
    ///
    pub(crate) fn target_pointer_layout(
        &self,
        type_: MonomorphicLIRTargetPointerType,
    ) -> Option<ABIPointerLayout> {
        let pointer_layout = self.target_description.c_abi()?.pointer();
        if let MonomorphicLIRTargetPointerType::CPtr(pointer) = type_ {
            match pointer.base_type() {
                MonomorphicLIRCPointerBaseType::TargetInteger(type_) => {
                    self.target_integer_layout(type_)?;
                }
                MonomorphicLIRCPointerBaseType::CRawPointer => {}
            }
        }
        Some(pointer_layout)
    }

    /// Returns the concrete entry roots selected by the generic-LIR root policy.
    pub fn roots(&self) -> &[MonomorphicLIRFunctionID] {
        &self.roots
    }

    /// Returns canonical nonempty tuple shapes in child-before-parent order.
    pub fn tuple_types(&self) -> &[MonomorphicLIRTupleType] {
        &self.tuple_types
    }

    /// Resolves a structural tuple identity only in its exact owning program.
    pub fn tuple_type(&self, id: MonomorphicLIRTupleID) -> Option<&MonomorphicLIRTupleType> {
        (id.owner == self.id)
            .then(|| self.tuple_types.get(id.index))
            .flatten()
            .filter(|tuple| tuple.id == id)
    }

    /// Returns canonical compact Array shapes in kind-local identity order.
    pub fn array_types(&self) -> &[MonomorphicLIRArrayType] {
        &self.array_types
    }

    /// Resolves a structural Array identity only in its exact owning program.
    pub fn array_type(&self, id: MonomorphicLIRArrayID) -> Option<&MonomorphicLIRArrayType> {
        (id.owner == self.id)
            .then(|| self.array_types.get(id.index))
            .flatten()
            .filter(|array| array.id == id)
    }

    /// Returns tuple and Array identities in child-before-parent order.
    pub fn structural_types(&self) -> &[MonomorphicLIRStructuralType] {
        &self.structural_types
    }

    /// Returns reachable enums in deterministic specialization-plan order.
    pub fn enum_definitions(&self) -> &[MonomorphicLIREnumDefinition] {
        &self.enum_definitions
    }

    /// Resolves an enum identity only within this exact program.
    pub fn enum_definition(
        &self,
        id: MonomorphicLIREnumID,
    ) -> Option<&MonomorphicLIREnumDefinition> {
        (id.owner == self.id)
            .then(|| self.enum_definitions.get(id.index))
            .flatten()
            .filter(|definition| definition.id == id)
    }

    /// Resolves one owner-qualified enum case exactly.
    pub fn enum_case(&self, id: MonomorphicLIREnumCaseID) -> Option<&MonomorphicLIREnumCase> {
        self.enum_definition(id.enumeration())?.case(id)
    }

    /// Resolves one owner-qualified payload slot exactly.
    pub fn enum_payload_slot(
        &self,
        id: MonomorphicLIREnumPayloadSlotID,
    ) -> Option<&MonomorphicLIREnumPayloadSlot> {
        self.enum_definition(id.case().enumeration())?
            .payload_slot(id)
    }

    /// Returns reachable nominal definitions in deterministic plan order.
    pub fn struct_definitions(&self) -> &[MonomorphicLIRStructDefinition] {
        &self.struct_definitions
    }

    /// Resolves a nominal identity only when it belongs to this exact program.
    pub fn struct_definition(
        &self,
        id: MonomorphicLIRStructID,
    ) -> Option<&MonomorphicLIRStructDefinition> {
        (id.owner == self.id)
            .then(|| self.struct_definitions.get(id.index))
            .flatten()
            .filter(|definition| definition.id == id)
    }

    /// Resolves the definition denoted by an exact memberwise constructor.
    pub fn struct_definition_for_constructor(
        &self,
        constructor: MonomorphicLIRStructConstructorID,
    ) -> Option<&MonomorphicLIRStructDefinition> {
        self.struct_definition(constructor.structure())
            .filter(|definition| definition.constructor() == constructor)
    }

    /// Resolves an owner-qualified stored-field identity exactly.
    pub fn stored_field(&self, id: MonomorphicLIRFieldID) -> Option<&MonomorphicLIRStoredField> {
        self.struct_definition(id.structure())?.field(id)
    }

    /// Returns every reachable function in deterministic discovery order.
    pub fn functions(&self) -> &[MonomorphicLIRFunction] {
        &self.functions
    }

    /// Resolves an ID only when it belongs to this exact program owner.
    pub fn function(&self, id: MonomorphicLIRFunctionID) -> Option<&MonomorphicLIRFunction> {
        (id.owner == self.id)
            .then(|| self.functions.get(id.index))
            .flatten()
    }
}

/// Whether source semantics permit replacing one logical stored field.
///
/// This remains a logical operation contract. It neither chooses physical
/// storage nor implies that [`MonomorphicLIRInstructionKind::UpdateField`]
/// mutates an address in place.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MonomorphicLIRStoredFieldMutability {
    /// The field may be supplied during construction but not later replaced.
    Immutable,
    /// A functional aggregate update may replace the field's logical value.
    Mutable,
}

impl MonomorphicLIRStoredFieldMutability {
    /// Returns the source introducer represented by this semantic property.
    pub const fn introducer_spelling(self) -> &'static str {
        match self {
            Self::Immutable => "let",
            Self::Mutable => "var",
        }
    }

    /// Reports whether aggregate update is valid for this field.
    pub const fn permits_replacement(self) -> bool {
        matches!(self, Self::Mutable)
    }
}

/// One logical stored field in a sealed nominal definition.
#[derive(Debug)]
pub struct MonomorphicLIRStoredField {
    id: MonomorphicLIRFieldID,
    name: String,
    source_span: Span,
    type_: MonomorphicLIRType,
    mutability: MonomorphicLIRStoredFieldMutability,
}

impl MonomorphicLIRStoredField {
    /// Returns the field's exact owner-qualified identity.
    pub const fn id(&self) -> MonomorphicLIRFieldID {
        self.id
    }

    /// Returns the source-facing owner-local field name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the complete source extent of the field declaration.
    pub const fn source_span(&self) -> Span {
        self.source_span
    }

    /// Returns the field's closed logical value type.
    pub const fn type_(&self) -> MonomorphicLIRType {
        self.type_
    }

    /// Returns whether the field has `let` or `var` replacement semantics.
    pub const fn mutability(&self) -> MonomorphicLIRStoredFieldMutability {
        self.mutability
    }
}

/// One canonical nonempty structural tuple shape.
///
/// Elements retain logical order and may include `Unit` without erasure.
/// Physical aggregation, padding, and zero-sized representation belong to a
/// backend; this descriptor records only the type identity required by sealed
/// SSA relationships.
#[derive(Debug)]
pub struct MonomorphicLIRTupleType {
    id: MonomorphicLIRTupleID,
    elements: Vec<MonomorphicLIRType>,
    requires_runtime_layout: bool,
}

impl MonomorphicLIRTupleType {
    /// Returns this shape's canonical program-owned identity.
    pub const fn id(&self) -> MonomorphicLIRTupleID {
        self.id
    }

    /// Returns the closed structural type denoted by this descriptor.
    pub const fn type_(&self) -> MonomorphicLIRType {
        MonomorphicLIRType::Tuple(self.id)
    }

    /// Returns ordered logical element types without physical erasure.
    pub fn elements(&self) -> &[MonomorphicLIRType] {
        &self.elements
    }

    /// Returns whether reachable runtime use requires this tuple carrier.
    ///
    /// A metadata-only tuple may be retained to type an impossible enum case
    /// without forcing physical layout of its transitive elements.
    pub const fn requires_runtime_layout(&self) -> bool {
        self.requires_runtime_layout
    }
}

/// One canonical compact fixed-array shape.
///
/// `count` retains the closed target-`Int` value without making host `usize`
/// part of language identity. `element` occurs once even when the count is
/// large. Physical array layout and backend cardinality limits remain later
/// concerns.
#[derive(Debug)]
pub struct MonomorphicLIRArrayType {
    id: MonomorphicLIRArrayID,
    count: i128,
    element: MonomorphicLIRType,
    requires_runtime_layout: bool,
}

impl MonomorphicLIRArrayType {
    /// Returns this shape's canonical program-owned identity.
    pub const fn id(&self) -> MonomorphicLIRArrayID {
        self.id
    }

    /// Returns the closed structural type denoted by this descriptor.
    pub const fn type_(&self) -> MonomorphicLIRType {
        MonomorphicLIRType::Array(self.id)
    }

    /// Returns the exact nonnegative compile-time cardinality.
    pub const fn count(&self) -> i128 {
        self.count
    }

    /// Returns the one logical element type retained independent of count.
    pub const fn element(&self) -> MonomorphicLIRType {
        self.element
    }

    /// Returns whether executable storage requires a carrier for this Array.
    pub const fn requires_runtime_layout(&self) -> bool {
        self.requires_runtime_layout
    }

    /// Returns whether physical layout must recurse through the element type.
    ///
    /// A zero-count Array retains `T` as logical metadata without a storage
    /// dependency. A metadata-only Array likewise requests no carrier.
    pub const fn requires_element_runtime_layout(&self) -> bool {
        self.requires_runtime_layout && self.count > 0
    }
}

/// One reachable nominal enum with distinct source and runtime inventories.
#[derive(Debug)]
pub struct MonomorphicLIREnumDefinition {
    id: MonomorphicLIREnumID,
    display_name: String,
    source_span: Span,
    indexed_case_count: usize,
    cases: Vec<MonomorphicLIREnumCase>,
    runtime_possible_cases: Vec<MonomorphicLIREnumCaseID>,
    requires_runtime_layout: bool,
}

impl MonomorphicLIREnumDefinition {
    /// Returns this definition's program-owned nominal identity.
    pub const fn id(&self) -> MonomorphicLIREnumID {
        self.id
    }

    /// Returns the exact closed value type denoted by this definition.
    pub const fn type_(&self) -> MonomorphicLIRType {
        MonomorphicLIRType::Enum(self.id)
    }

    /// Returns the source-facing name, which is diagnostic rather than identity.
    pub fn display_name(&self) -> &str {
        &self.display_name
    }

    /// Returns the complete source extent of the enum declaration.
    pub const fn source_span(&self) -> Span {
        self.source_span
    }

    /// Returns cases in flattened source declaration order.
    pub fn cases(&self) -> &[MonomorphicLIREnumCase] {
        &self.cases
    }

    /// Returns the source-ordered subset that can contribute runtime values.
    ///
    /// The positions in this slice are not physical tags; each case retains
    /// its original source ordinal.
    pub fn runtime_possible_cases(&self) -> &[MonomorphicLIREnumCaseID] {
        &self.runtime_possible_cases
    }

    /// Returns whether reachable runtime use requires this enum carrier.
    ///
    /// Complete metadata for an impossible outer payload can retain an enum
    /// whose physical carrier is never required.
    pub const fn requires_runtime_layout(&self) -> bool {
        self.requires_runtime_layout
    }

    /// Resolves a case only when owner, ordinal, and stored identity agree.
    pub fn case(&self, id: MonomorphicLIREnumCaseID) -> Option<&MonomorphicLIREnumCase> {
        (id.enumeration() == self.id)
            .then(|| self.cases.get(id.ordinal()))
            .flatten()
            .filter(|case| case.id == id)
    }

    /// Resolves a slot only when every owner and ordinal agrees.
    pub fn payload_slot(
        &self,
        id: MonomorphicLIREnumPayloadSlotID,
    ) -> Option<&MonomorphicLIREnumPayloadSlot> {
        self.case(id.case())?
            .payload
            .get(id.ordinal())
            .filter(|slot| slot.id == id)
    }
}

/// One complete case in a sealed nominal enum definition.
#[derive(Debug)]
pub struct MonomorphicLIREnumCase {
    id: MonomorphicLIREnumCaseID,
    name: String,
    source_span: Span,
    name_span: Span,
    payload: Vec<MonomorphicLIREnumPayloadSlot>,
}

impl MonomorphicLIREnumCase {
    /// Returns this case's exact nominal owner and ordinal.
    pub const fn id(&self) -> MonomorphicLIREnumCaseID {
        self.id
    }

    /// Returns the owner-local case spelling.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the complete source extent of this case occurrence.
    pub const fn source_span(&self) -> Span {
        self.source_span
    }

    /// Returns the source extent of the case name.
    pub const fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the complete payload product in declaration order.
    pub fn payload(&self) -> &[MonomorphicLIREnumPayloadSlot] {
        &self.payload
    }
}

/// One exact sealed payload position and its closed logical type.
#[derive(Debug)]
pub struct MonomorphicLIREnumPayloadSlot {
    id: MonomorphicLIREnumPayloadSlotID,
    external_label: Option<String>,
    declaration_evidence_span: Span,
    type_expression_span: Span,
    declared_type: MonomorphicLIRType,
}

impl MonomorphicLIREnumPayloadSlot {
    /// Returns this slot's exact owner-qualified identity.
    pub const fn id(&self) -> MonomorphicLIREnumPayloadSlotID {
        self.id
    }

    /// Returns the construction label, or `None` for a positional slot.
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the source evidence introducing this payload position.
    pub const fn declaration_evidence_span(&self) -> Span {
        self.declaration_evidence_span
    }

    /// Returns the source extent of the written type expression.
    pub const fn type_expression_span(&self) -> Span {
        self.type_expression_span
    }

    /// Returns the closed logical type stored in this slot.
    pub const fn type_(&self) -> MonomorphicLIRType {
        self.declared_type
    }
}

/// One reachable nominal product with all transitive field types closed.
#[derive(Debug)]
pub struct MonomorphicLIRStructDefinition {
    id: MonomorphicLIRStructID,
    display_name: String,
    source_span: Span,
    /// Field count copied before sealing the definition's field sequence.
    ///
    /// Exact owner and ordinal checks cannot detect a missing suffix by
    /// themselves. This private checksum lets publication validation prove the
    /// sequence is complete without exposing redundant state to clients.
    indexed_field_count: usize,
    fields: Vec<MonomorphicLIRStoredField>,
    requires_runtime_layout: bool,
}

impl MonomorphicLIRStructDefinition {
    /// Returns this definition's program-owned nominal identity.
    pub const fn id(&self) -> MonomorphicLIRStructID {
        self.id
    }

    /// Returns the canonical closed value type denoted by this definition.
    pub const fn type_(&self) -> MonomorphicLIRType {
        MonomorphicLIRType::Struct(self.id)
    }

    /// Returns the one memberwise constructor associated with this definition.
    pub const fn constructor(&self) -> MonomorphicLIRStructConstructorID {
        MonomorphicLIRStructConstructorID::new(self.id)
    }

    /// Returns the source-facing name, which is diagnostic rather than identity.
    pub fn display_name(&self) -> &str {
        &self.display_name
    }

    /// Returns the complete source extent of the nominal declaration.
    pub const fn source_span(&self) -> Span {
        self.source_span
    }

    /// Returns complete logical fields in declaration order.
    pub fn fields(&self) -> &[MonomorphicLIRStoredField] {
        &self.fields
    }

    /// Returns whether reachable runtime use requires this struct carrier.
    ///
    /// Metadata-only definitions remain exact logical types but do not ask a
    /// backend to realize potentially recursive fields.
    pub const fn requires_runtime_layout(&self) -> bool {
        self.requires_runtime_layout
    }

    /// Resolves a field only when owner, ordinal, and stored identity agree.
    pub fn field(&self, id: MonomorphicLIRFieldID) -> Option<&MonomorphicLIRStoredField> {
        (id.structure() == self.id)
            .then(|| self.fields.get(id.ordinal()))
            .flatten()
            .filter(|field| field.id == id)
    }
}

/// Why one concrete function entered the reachable program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRFunctionOrigin {
    /// The generic-LIR root policy selected the function directly.
    Root {
        /// Source location of the root declaration, when source-derived.
        source_span: Option<Span>,
    },
    /// A concrete direct call made the function reachable.
    Call {
        /// The already-monomorphized caller.
        caller: MonomorphicLIRFunctionID,
        /// Source location of the call instruction.
        source_span: Option<Span>,
    },
    /// A closed conformance table made a requirement implementation reachable.
    Evidence {
        /// The concrete function whose environment retained the conformance.
        consumer: MonomorphicLIRFunctionID,
        /// Best available source location for the evidence use.
        source_span: Option<Span>,
    },
}

/// One concrete function instance with no generic environment.
///
/// The entry and every edge use function-owned block identities. The block
/// vector retains deterministic presentation order but carries no control-flow
/// meaning.
#[derive(Debug)]
pub struct MonomorphicLIRFunction {
    id: MonomorphicLIRFunctionID,
    display_name: String,
    linkage_name: String,
    origin: MonomorphicLIRFunctionOrigin,
    source_span: Option<Span>,
    effects: LIRCallableEffects,
    evidence: Vec<MonomorphicLIRConformance>,
    parameters: Vec<MonomorphicLIRParameter>,
    logical_result_type: MonomorphicLIRType,
    return_type: MonomorphicLIRType,
    entry_block_id: MonomorphicLIRBlockID,
    blocks: Vec<MonomorphicLIRBlock>,
}

impl MonomorphicLIRFunction {
    /// Returns this function's identity in the owning monomorphic program.
    pub const fn id(&self) -> MonomorphicLIRFunctionID {
        self.id
    }
    /// Returns the source-facing base name, which need not be unique.
    pub fn display_name(&self) -> &str {
        &self.display_name
    }
    /// Returns the deterministic, program-wide unique native linkage symbol.
    pub fn linkage_name(&self) -> &str {
        &self.linkage_name
    }
    /// Returns the first reachability reason recorded for this instance.
    pub const fn origin(&self) -> MonomorphicLIRFunctionOrigin {
        self.origin
    }
    /// Returns the function declaration's source location.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    /// Returns the source callable effects retained for backend-boundary audit.
    pub const fn effects(&self) -> LIRCallableEffects {
        self.effects
    }
    /// Returns closed conformance tables in enclosing-to-inner frame order.
    pub fn evidence(&self) -> &[MonomorphicLIRConformance] {
        &self.evidence
    }
    /// Returns runtime parameters in source signature order.
    pub fn parameters(&self) -> &[MonomorphicLIRParameter] {
        &self.parameters
    }
    /// Returns the result type observed by Lace source.
    ///
    pub const fn logical_result_type(&self) -> MonomorphicLIRType {
        self.logical_result_type
    }
    /// Returns the concrete internal outcome type transferred to callers.
    ///
    /// This differs from [`Self::logical_result_type`] only for state-threaded
    /// functions with one or more `inout` parameters.
    ///
    pub const fn return_type(&self) -> MonomorphicLIRType {
        self.return_type
    }

    /// Returns the exact block at which execution of this function begins.
    pub const fn entry_block_id(&self) -> MonomorphicLIRBlockID {
        self.entry_block_id
    }

    /// Returns blocks in their LIR presentation order.
    pub fn blocks(&self) -> &[MonomorphicLIRBlock] {
        &self.blocks
    }

    /// Finds one exact block without interpreting its ID as presentation order.
    pub fn find_block(&self, id: MonomorphicLIRBlockID) -> Option<&MonomorphicLIRBlock> {
        self.blocks.iter().find(|block| block.id == id)
    }
}

/// Closed conformance metadata retained for future static requirement calls.
#[derive(Debug)]
pub struct MonomorphicLIRConformance {
    description: String,
    requirement_targets: Vec<MonomorphicLIRCallable>,
}

impl MonomorphicLIRConformance {
    /// Returns a deterministic human-readable description for diagnostics and dumps.
    pub fn description(&self) -> &str {
        &self.description
    }
    /// Returns targets in protocol requirement declaration order.
    pub fn requirement_targets(&self) -> &[MonomorphicLIRCallable] {
        &self.requirement_targets
    }
}

/// One runtime function parameter and its entry SSA definition.
#[derive(Debug)]
pub struct MonomorphicLIRParameter {
    name: String,
    value: MonomorphicLIRValueID,
    passing_mode: LIRParameterPassingMode,
    type_: MonomorphicLIRType,
}

impl MonomorphicLIRParameter {
    /// Returns the source-facing parameter name or a deterministic fallback.
    pub fn name(&self) -> &str {
        &self.name
    }
    /// Returns the SSA value seeded from the matching native argument.
    pub const fn value(&self) -> MonomorphicLIRValueID {
        self.value
    }
    /// Returns whether this value is copied in or also threaded back out.
    ///
    pub const fn passing_mode(&self) -> LIRParameterPassingMode {
        self.passing_mode
    }
    /// Returns the concrete runtime parameter type.
    pub const fn type_(&self) -> MonomorphicLIRType {
        self.type_
    }
}

/// Closed logical runtime types admitted by monomorphic LIR.
///
/// This vocabulary deliberately precedes physical representation. In
/// particular, `Unit` and `Struct` values still describe ordinary typed SSA
/// relationships even when a later backend can erase their storage payload.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MonomorphicLIRType {
    /// One of the two values of the built-in Bool type.
    Bool,
    /// The target-independent ordinary `Core.Byte` scalar.
    Byte,
    /// One immutable length-bearing `Core.String` value.
    String,
    /// The singleton value of the built-in Unit type.
    Unit,
    /// The selected target's ordinary Lace signed integer.
    ///
    /// Its logical identity is distinct from every foreign ABI carrier. The
    /// program's Lace data layout is the sole authority for physical width and
    /// alignment at native lowering.
    Int,
    /// A signed, two's-complement 32-bit integer.
    Int32,
    /// A target-owned C or POSIX integer with layout facts in the program.
    TargetInteger(MonomorphicLIRTargetIntegerType),
    /// An opaque target-owned C pointer with layout facts in the program.
    ///
    TargetPointer(MonomorphicLIRTargetPointerType),
    /// One canonical nonempty structural tuple shape.
    Tuple(MonomorphicLIRTupleID),
    /// One canonical compact fixed-array shape.
    Array(MonomorphicLIRArrayID),
    /// One exact program-owned nominal enum instance.
    Enum(MonomorphicLIREnumID),
    /// One exact program-owned nominal product instance.
    Struct(MonomorphicLIRStructID),
}

/// Logical identities of target-owned integers admitted by monomorphic LIR.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MonomorphicLIRTargetIntegerType {
    /// The target's C `int` carrier.
    CInt,
    /// The target's C `size_t` carrier.
    CSize,
    /// The target's POSIX `ssize_t` carrier.
    POSIXSSize,
}

impl MonomorphicLIRTargetIntegerType {
    /// Returns the stable qualified Lace spelling used in dumps and errors.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::CInt => "C.Int",
            Self::CSize => "C.Size",
            Self::POSIXSSize => "POSIX.SSize",
        }
    }
}

/// Logical identities of opaque target-owned C pointers in monomorphic LIR.
///
/// `C.RawPtr` is one direct carrier identity. `C.Ptr<T>` is instead a
/// structural type constructor, so its case retains the complete closed
/// application chain in [`MonomorphicLIRCPointerType`]. Both cases deliberately
/// omit physical layout, nullability promises, access rights, and pointee
/// storage behavior.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MonomorphicLIRTargetPointerType {
    /// The opaque C `void*` carrier `C.RawPtr`.
    ///
    CRawPointer,
    /// One or more applications of the authenticated `C.Ptr<T>` constructor.
    ///
    CPtr(MonomorphicLIRCPointerType),
}

impl MonomorphicLIRTargetPointerType {
    /// Returns the complete qualified Lace spelling of this logical type.
    ///
    pub fn qualified_name(self) -> String {
        match self {
            Self::CRawPointer => "C.RawPtr".to_owned(),
            Self::CPtr(pointer) => pointer.qualified_name(),
        }
    }
}

/// The closed structural identity of one `C.Ptr<...>` application chain.
///
/// The initial foreign-object subset admits only target-owned integer carriers,
/// `C.RawPtr`, and recursive `C.Ptr` applications. A nonzero constructor count
/// plus the chain's base type therefore preserves every admitted shape without
/// retaining specialization-plan IDs or allocating a recursive public type.
/// The count describes logical constructor applications; it does not grant
/// dereference operations or promise a particular address model.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MonomorphicLIRCPointerType {
    constructor_application_count: NonZeroUsize,
    base_type: MonomorphicLIRCPointerBaseType,
}

impl MonomorphicLIRCPointerType {
    /// Creates the innermost `C.Ptr<Base>` application during publication.
    ///
    fn from_base_type(base_type: MonomorphicLIRCPointerBaseType) -> Self {
        Self {
            constructor_application_count: NonZeroUsize::MIN,
            base_type,
        }
    }

    /// Wraps this closed chain in one additional outer `C.Ptr<...>` application.
    ///
    fn with_outer_application(self) -> Self {
        let count = self
            .constructor_application_count
            .get()
            .checked_add(1)
            .expect("closed C.Ptr application depth fits in usize");
        Self {
            constructor_application_count: NonZeroUsize::new(count)
                .expect("adding one to a nonzero application count remains nonzero"),
            ..self
        }
    }

    /// Returns the number of nested logical `C.Ptr<...>` applications.
    ///
    pub const fn constructor_application_count(self) -> NonZeroUsize {
        self.constructor_application_count
    }

    /// Returns the base type beneath every `C.Ptr` application in this chain.
    ///
    pub const fn base_type(self) -> MonomorphicLIRCPointerBaseType {
        self.base_type
    }

    /// Returns the complete qualified Lace spelling of this logical type.
    ///
    pub fn qualified_name(self) -> String {
        let application_count = self.constructor_application_count.get();
        let base_name = self.base_type.qualified_name();
        let mut name = String::with_capacity(
            application_count * ("C.Ptr<".len() + ">".len()) + base_name.len(),
        );
        for _ in 0..application_count {
            name.push_str("C.Ptr<");
        }
        name.push_str(base_name);
        for _ in 0..application_count {
            name.push('>');
        }
        name
    }
}

/// The **base type** is the innermost non-`C.Ptr` pointee in a C pointer chain.
///
/// This base is exactly the authenticated foreign-object carrier subset.
/// Ordinary Lace types and `Unit` cannot inhabit the representation because
/// semantic checking rejects them before generic LIR is published.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MonomorphicLIRCPointerBaseType {
    /// One exact target-owned C or POSIX integer carrier.
    ///
    TargetInteger(MonomorphicLIRTargetIntegerType),
    /// The opaque `C.RawPtr` carrier used as a pointer's pointee object type.
    ///
    CRawPointer,
}

impl MonomorphicLIRCPointerBaseType {
    /// Returns the qualified Lace spelling of this base foreign-object type.
    ///
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::TargetInteger(type_) => type_.qualified_name(),
            Self::CRawPointer => "C.RawPtr",
        }
    }
}

/// One basic block with an explicit terminator.
///
/// Block parameters define ordered SSA values at block entry. Every incoming
/// edge supplies one argument for each parameter. Display names are optional
/// diagnostic metadata; the function-owned block ID alone identifies this
/// block to control-flow consumers.
#[derive(Debug)]
pub struct MonomorphicLIRBlock {
    id: MonomorphicLIRBlockID,
    display_name: Option<String>,
    source_span: Option<Span>,
    parameters: Vec<MonomorphicLIRBlockParameter>,
    instructions: Vec<MonomorphicLIRInstruction>,
    terminator: MonomorphicLIRTerminator,
}

impl MonomorphicLIRBlock {
    /// Returns this block's function-owned stable identity.
    pub const fn id(&self) -> MonomorphicLIRBlockID {
        self.id
    }

    /// Returns optional human-oriented metadata that never identifies a block.
    pub fn display_name(&self) -> Option<&str> {
        self.display_name.as_deref()
    }

    /// Returns the source location from which this block was lowered.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }

    /// Returns the ordered SSA definitions supplied by every incoming edge.
    pub fn parameters(&self) -> &[MonomorphicLIRBlockParameter] {
        &self.parameters
    }

    /// Returns instructions in execution order.
    pub fn instructions(&self) -> &[MonomorphicLIRInstruction] {
        &self.instructions
    }

    /// Returns the mandatory final control-flow operation.
    pub const fn terminator(&self) -> &MonomorphicLIRTerminator {
        &self.terminator
    }
}

/// One typed SSA definition introduced at the entry of a basic block.
#[derive(Debug)]
pub struct MonomorphicLIRBlockParameter {
    value: MonomorphicLIRValueID,
    type_: MonomorphicLIRType,
    source_span: Option<Span>,
}

impl MonomorphicLIRBlockParameter {
    /// Returns the runtime value defined by this block parameter.
    pub const fn value(&self) -> MonomorphicLIRValueID {
        self.value
    }

    /// Returns the runtime type required of the corresponding edge argument.
    pub const fn type_(&self) -> MonomorphicLIRType {
        self.type_
    }

    /// Returns the source range that introduced this incoming value, when any.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }
}

/// One executable instruction and its fresh SSA result.
#[derive(Debug)]
pub struct MonomorphicLIRInstruction {
    result: MonomorphicLIRValueID,
    result_type: MonomorphicLIRType,
    source_span: Option<Span>,
    kind: MonomorphicLIRInstructionKind,
}

impl MonomorphicLIRInstruction {
    /// Returns the value defined by this instruction.
    pub const fn result(&self) -> MonomorphicLIRValueID {
        self.result
    }
    /// Returns the concrete runtime type of the result.
    pub const fn result_type(&self) -> MonomorphicLIRType {
        self.result_type
    }
    /// Returns the source location of this operation, when source-derived.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    /// Returns the executable operation.
    pub const fn kind(&self) -> &MonomorphicLIRInstructionKind {
        &self.kind
    }
}

/// Executable bounds evidence for one fixed-Array index check.
///
/// There is deliberately no deferred state at this boundary. A native backend
/// may omit a guard only for the exact compile-time index retained by
/// `KnownInBounds`; every other valid check must guard its runtime operand.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRArrayBoundsEvidence {
    /// Specialization proved this exact index lies within the closed Array.
    KnownInBounds { index: i128 },
    /// Native lowering must trap unless the runtime index lies within bounds.
    RuntimeGuardRequired,
}

/// Specialization-complete bounds evidence for one foreign byte region.
///
/// Deferred generic evidence cannot reach the sealed graph. A backend may
/// omit the guard only when both exact bounds were proved against the source
/// extent; otherwise it must execute the complete overflow-safe check.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRForeignByteRegionBoundsEvidence {
    /// Specialization proved one exact interval lies within the source extent.
    KnownInBounds {
        /// Exact nonnegative starting offset.
        start: i128,
        /// Exact nonnegative selected extent.
        count: i128,
    },
    /// Native lowering must check both runtime bounds before the foreign call.
    RuntimeGuardRequired,
}

/// One sealed ordinary source that can back a call-scoped byte region.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRForeignByteRegionSource {
    /// One by-value fixed Byte Array exposed read-only.
    ReadOnlyArray {
        array: MonomorphicLIRArrayID,
        value: MonomorphicLIRValueID,
    },
    /// One by-value length-bearing String descriptor exposed read-only.
    ReadOnlyString { value: MonomorphicLIRValueID },
    /// One fixed Byte Array republished after native return.
    MutableArray {
        array: MonomorphicLIRArrayID,
        value: MonomorphicLIRValueID,
    },
}

impl MonomorphicLIRForeignByteRegionSource {
    /// Returns the native access mode authenticated for this source.
    pub const fn kind(self) -> ForeignByteRegionKind {
        match self {
            Self::ReadOnlyArray { .. } | Self::ReadOnlyString { .. } => {
                ForeignByteRegionKind::ReadOnly
            }
            Self::MutableArray { .. } => ForeignByteRegionKind::Mutable,
        }
    }

    /// Returns the already evaluated ordinary SSA source value.
    pub const fn value(self) -> MonomorphicLIRValueID {
        match self {
            Self::ReadOnlyArray { value, .. }
            | Self::ReadOnlyString { value }
            | Self::MutableArray { value, .. } => value,
        }
    }

    /// Returns the closed Array descriptor when Array storage backs the source.
    pub const fn array(self) -> Option<MonomorphicLIRArrayID> {
        match self {
            Self::ReadOnlyArray { array, .. } | Self::MutableArray { array, .. } => Some(array),
            Self::ReadOnlyString { .. } => None,
        }
    }
}

/// One sealed call-scoped byte-region operand.
///
/// The operand describes a temporary native adapter view without producing a
/// region-typed SSA value. `bounds_check` identifies the sole dominating proof
/// over this exact source descriptor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MonomorphicLIRForeignByteRegionArgument {
    source: MonomorphicLIRForeignByteRegionSource,
    start: MonomorphicLIRValueID,
    count: MonomorphicLIRValueID,
    bounds_check: MonomorphicLIRValueID,
}

impl MonomorphicLIRForeignByteRegionArgument {
    /// Returns whether native access is read-only or mutable.
    pub const fn kind(self) -> ForeignByteRegionKind {
        self.source.kind()
    }

    /// Returns the exact evaluated source descriptor.
    pub const fn source(self) -> MonomorphicLIRForeignByteRegionSource {
        self.source
    }

    /// Returns the target-`Int` starting-offset operand.
    pub const fn start(self) -> MonomorphicLIRValueID {
        self.start
    }

    /// Returns the target-`Int` selected-extent operand.
    pub const fn count(self) -> MonomorphicLIRValueID {
        self.count
    }

    /// Returns the dominating same-source bounds-check result.
    pub const fn bounds_check(self) -> MonomorphicLIRValueID {
        self.bounds_check
    }
}

/// One logical operand of a region-bearing direct foreign call.
///
/// Keeping region operands distinct from ordinary values prevents backend
/// expansion into pointer/count slots from changing the sealed logical
/// parameter order or manufacturing a pointer-shaped Lace value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRForeignCallArgument {
    /// One ordinary by-value logical operand.
    Value(MonomorphicLIRValueID),
    /// One compiler-owned call-scoped byte-region adapter operand.
    ByteRegion(MonomorphicLIRForeignByteRegionArgument),
}

/// One checked index and replacement value in a functional Array update.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MonomorphicLIRArrayElementUpdate {
    checked_index: MonomorphicLIRValueID,
    value: MonomorphicLIRValueID,
}

impl MonomorphicLIRArrayElementUpdate {
    /// Returns the same-Array checked index that designates the replaced element.
    pub const fn checked_index(&self) -> MonomorphicLIRValueID {
        self.checked_index
    }

    /// Returns the new logical element value.
    pub const fn value(&self) -> MonomorphicLIRValueID {
        self.value
    }
}

/// Executable operations only; generic materialization has no counterpart.
#[derive(Debug)]
pub enum MonomorphicLIRInstructionKind {
    /// Materializes the singleton Unit value.
    UnitConstant,
    /// Materializes one of the two Bool values.
    BooleanConstant(bool),
    /// Materializes one mathematical integer under its exact logical type.
    IntegerConstant(i128),
    /// Materializes one exact immutable static UTF-8 String value.
    StringLiteral(LIRStaticUTF8Value),
    /// Observes a String value's explicit UTF-8 code-unit count.
    StringCodeUnitCount { operand: MonomorphicLIRValueID },
    /// Observes one UTF-8 code unit under complete bounds evidence.
    StringCodeUnit {
        operand: MonomorphicLIRValueID,
        index: MonomorphicLIRValueID,
        bounds_evidence: LIRStringBoundsEvidence,
    },
    /// Produces one complete structural tuple from ordered logical elements.
    ConstructTuple {
        elements: Vec<MonomorphicLIRValueID>,
    },
    /// Produces one complete fixed-array value from ordered elements.
    ConstructArray {
        elements: Vec<MonomorphicLIRValueID>,
    },
    /// Copies one evaluated value into a known number of logical Array places.
    RepeatArray {
        element: MonomorphicLIRValueID,
        count: usize,
    },
    /// Produces one Array descriptor's cardinality as runtime `Int`.
    ArrayCount {
        array: MonomorphicLIRArrayID,
        evaluated_base: Option<MonomorphicLIRValueID>,
    },
    /// Checks one logical Array index under complete bounds evidence.
    CheckArrayIndex {
        array: MonomorphicLIRArrayID,
        index: MonomorphicLIRValueID,
        bounds_evidence: MonomorphicLIRArrayBoundsEvidence,
    },
    /// Checks `[start, start + count)` before any later logical argument.
    CheckForeignByteRegionBounds {
        /// The already-evaluated source and storage-specific extent authority.
        source: MonomorphicLIRForeignByteRegionSource,
        /// The already-evaluated target-`Int` starting offset.
        start: MonomorphicLIRValueID,
        /// The already-evaluated target-`Int` selected extent.
        count: MonomorphicLIRValueID,
        /// The specialization-complete proof or runtime obligation.
        bounds_evidence: MonomorphicLIRForeignByteRegionBoundsEvidence,
    },
    /// Selects one logical Array element through a same-Array checked index.
    SelectArrayElement {
        array: MonomorphicLIRArrayID,
        base: MonomorphicLIRValueID,
        checked_index: MonomorphicLIRValueID,
    },
    /// Produces a copy of an Array with one or more elements replaced.
    ///
    /// The operation leaves `base` unchanged. A single update may carry a
    /// runtime-checked index; a batch has pairwise-distinct statically known
    /// indices and therefore represents disjoint logical element places even
    /// when the element type has no physical payload.
    UpdateArrayElements {
        array: MonomorphicLIRArrayID,
        base: MonomorphicLIRValueID,
        updates: Vec<MonomorphicLIRArrayElementUpdate>,
    },
    /// Selects one logical tuple element by zero-based position.
    ProjectTupleElement {
        base: MonomorphicLIRValueID,
        ordinal: usize,
    },
    /// Produces a copy of a tuple with one logical element replaced.
    ///
    /// The operation has value semantics and leaves `base` unchanged.
    UpdateTupleElement {
        base: MonomorphicLIRValueID,
        ordinal: usize,
        value: MonomorphicLIRValueID,
    },
    /// Produces one complete nominal product through its typed constructor.
    ConstructStruct {
        /// The exact memberwise constructor selected by checked source.
        constructor: MonomorphicLIRStructConstructorID,
        /// One owner-qualified operand for every logical field, in order.
        initializers: Vec<MonomorphicLIRStructFieldInitializer>,
    },
    /// Produces one exact nominal case from its complete payload product.
    ConstructEnumCase {
        /// The exact owner-qualified case being constructed.
        case: MonomorphicLIREnumCaseID,
        /// One exact typed operand for every payload position, in order.
        initializers: Vec<MonomorphicLIREnumPayloadInitializer>,
    },
    /// Reads one exact logical field from an aggregate SSA value.
    ProjectField {
        /// The already-evaluated aggregate value being projected.
        base: MonomorphicLIRValueID,
        /// The owner-qualified field selected from `base`.
        field: MonomorphicLIRFieldID,
    },
    /// Produces a copy of an aggregate with one mutable field replaced.
    ///
    /// The operation has value semantics: it leaves `base` unchanged and does
    /// not assert that any address-backed storage exists.
    UpdateField {
        /// The aggregate whose other logical fields are preserved.
        base: MonomorphicLIRValueID,
        /// The exact mutable field whose value is replaced.
        field: MonomorphicLIRFieldID,
        /// The new logical field value.
        value: MonomorphicLIRValueID,
    },
    /// Invokes one exact function, external callable, or kernel operation.
    ///
    /// Every callable variant has a physical LLVM treatment once it reaches
    /// this sealed vocabulary. Bodyless foreign functions become calls through
    /// canonical external declarations, while compiler operations expand inline
    /// from their authenticated identities.
    Call {
        /// The exact operation selected by semantic checking and specialization.
        callable: MonomorphicLIRCallable,
        /// Function-local SSA operands in parameter order.
        arguments: Vec<MonomorphicLIRValueID>,
        /// Checked source authorization retained outside the runtime operands.
        authorization: LIRCallAuthorization,
    },
    /// Atomically spills regions, calls C, and reloads mutable regions.
    ///
    /// Region expansion and writeback are one backend operation so no
    /// representation-bearing carrier can escape between them.
    ForeignCall {
        /// The exact direct foreign declaration selected before sealing.
        callable: MonomorphicLIRCallable,
        /// Logical value and region operands in source parameter order.
        arguments: Vec<MonomorphicLIRForeignCallArgument>,
        /// Checked source authorization retained outside runtime operands.
        authorization: LIRCallAuthorization,
    },
}

/// One owner-qualified operand of a complete nominal construction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MonomorphicLIRStructFieldInitializer {
    field: MonomorphicLIRFieldID,
    value: MonomorphicLIRValueID,
}

impl MonomorphicLIRStructFieldInitializer {
    /// Returns the exact logical field initialized by this operand.
    pub const fn field(self) -> MonomorphicLIRFieldID {
        self.field
    }

    /// Returns the typed SSA value assigned to the field.
    pub const fn value(self) -> MonomorphicLIRValueID {
        self.value
    }
}

/// One owner-qualified operand of a complete enum payload construction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MonomorphicLIREnumPayloadInitializer {
    slot: MonomorphicLIREnumPayloadSlotID,
    value: MonomorphicLIRValueID,
}

impl MonomorphicLIREnumPayloadInitializer {
    /// Returns the exact payload position initialized by this operand.
    pub const fn slot(self) -> MonomorphicLIREnumPayloadSlotID {
        self.slot
    }

    /// Returns the typed SSA value assigned to the payload position.
    pub const fn value(self) -> MonomorphicLIRValueID {
        self.value
    }
}

/// A resolved callable identity with no overload or generic selection left.
///
/// Lace-defined functions own executable bodies; foreign declarations and
/// compiler operations are bodyless program-owned targets; kernel identities may
/// also occur in specialization evidence. Instruction calls accept kernel
/// identities only when their operands and result have representable
/// monomorphic-LIR types.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRCallable {
    /// A function owned by the same sealed program.
    Function(MonomorphicLIRFunctionID),
    /// A bodyless foreign function owned by the same sealed program.
    ForeignFunction(MonomorphicLIRForeignFunctionID),
    /// An authenticated compiler operation owned by the same sealed program.
    CompilerOperation(MonomorphicLIRCompilerOperationID),
    /// A compiler-known target retained for evidence and representable calls.
    KernelIntrinsic(MonomorphicLIRKernelIntrinsic),
}

/// Compiler-known callable identities retained by sealed monomorphic LIR.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRKernelIntrinsic {
    /// Sign-extends Int32 into the selected target's ordinary Lace Int.
    WidenInt32ToInt,
    /// Adds two Int32 values and traps if their mathematical sum is out of range.
    CheckedAddInt32,
    /// Subtracts two Int32 values and traps if their mathematical difference is out of range.
    CheckedSubtractInt32,
    /// Multiplies two Int32 values and traps if their mathematical product is out of range.
    CheckedMultiplyInt32,
    /// Divides two Int32 values toward zero.
    ///
    /// A zero divisor or the minimum-value/-1 overflow pair traps.
    CheckedDivideInt32,
    /// Computes signed Int32 remainder with the dividend's sign.
    ///
    /// A zero divisor or the minimum-value/-1 overflow pair traps.
    CheckedRemainderInt32,
    /// Returns true exactly when the left Int32 is less than the right one.
    ///
    /// Comparison uses signed mathematical ordering and cannot overflow.
    SignedLessThanInt32,
    /// Adds two target-resolved `Int` values and traps on signed overflow.
    CheckedAddInt,
    /// Subtracts two target-resolved `Int` values and traps on signed overflow.
    CheckedSubtractInt,
    /// Returns true exactly when the left target-resolved Int is less than the right one.
    ///
    /// Comparison uses signed mathematical ordering and cannot overflow.
    SignedLessThanInt,
    /// Terminates the current execution without returning.
    Trap,
}

/// A block's mandatory final control-flow operation and source metadata.
#[derive(Debug)]
pub struct MonomorphicLIRTerminator {
    source_span: Option<Span>,
    kind: MonomorphicLIRTerminatorKind,
}

impl MonomorphicLIRTerminator {
    /// Returns the source location of the terminating operation.
    pub const fn source_span(&self) -> Option<Span> {
        self.source_span
    }
    /// Returns the final control-flow operation.
    pub const fn kind(&self) -> &MonomorphicLIRTerminatorKind {
        &self.kind
    }
}

/// Control-flow operations that end a monomorphic LIR block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRTerminatorKind {
    /// Returns a function-local SSA value to the caller.
    Return(MonomorphicLIRValueID),
    /// Transfers control and ordered operands to one exact block.
    Branch(MonomorphicLIRBranchDestination),
    /// Selects one of two distinct destinations from a canonical Bool value.
    ConditionalBranch {
        /// The function-local Bool value that selects the destination.
        condition: MonomorphicLIRValueID,
        /// The destination selected when `condition` is true.
        true_destination: MonomorphicLIRBranchDestination,
        /// The destination selected when `condition` is false.
        false_destination: MonomorphicLIRBranchDestination,
    },
    /// Selects one destination from the complete runtime-possible case set.
    ///
    /// Every group is nonempty, targets a distinct edge, and retains cases in
    /// canonical definition order. Groups are ordered by the ascending ordinal
    /// of their first case; their flattened cases need not be globally ordered.
    /// Together the groups cover each runtime-possible case exactly once.
    SwitchEnum {
        /// The already-evaluated nominal enum value being selected.
        scrutinee: MonomorphicLIRValueID,
        /// A complete disjoint partition of runtime-possible cases by destination.
        case_groups: Vec<MonomorphicLIREnumSwitchCaseGroup>,
    },
    /// Ends after one available value of a sealed uninhabited logical type.
    Unreachable { source: MonomorphicLIRValueID },
    /// Ends after an authenticated unconditional trap call.
    Trap,
}

/// One nonempty set of sealed enum cases selecting the same control-flow edge.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonomorphicLIREnumSwitchCaseGroup {
    cases: Vec<MonomorphicLIREnumCaseID>,
    destination: MonomorphicLIRBranchDestination,
}

impl MonomorphicLIREnumSwitchCaseGroup {
    /// Returns program-owned cases in canonical enum-definition order.
    pub fn cases(&self) -> &[MonomorphicLIREnumCaseID] {
        &self.cases
    }

    /// Returns the edge selected when the scrutinee contains this case.
    pub const fn destination(&self) -> &MonomorphicLIRBranchDestination {
        &self.destination
    }
}

/// One control-flow edge and the ordered incoming operands it supplies.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonomorphicLIRBranchDestination {
    target: MonomorphicLIRBlockID,
    incoming: Vec<MonomorphicLIRIncomingOperand>,
}

/// The sealed origin of one destination block parameter.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MonomorphicLIRIncomingOperand {
    /// One SSA value already available in the predecessor block.
    Value(MonomorphicLIRValueID),
    /// One logical payload slot produced by an exact enum-switch edge.
    Payload(MonomorphicLIREnumPayloadSlotID),
}

impl MonomorphicLIRBranchDestination {
    /// Returns the exact target block.
    pub const fn target(&self) -> MonomorphicLIRBlockID {
        self.target
    }

    /// Returns operands paired positionally with the target's parameters.
    pub fn incoming(&self) -> &[MonomorphicLIRIncomingOperand] {
        &self.incoming
    }
}

/// Plans, specializes, and seals one generic-LIR program as an atomic request.
pub fn monomorphize_lir(
    source: &GenericLIRProgram,
) -> Result<MonomorphicLIRProgram, MonomorphizationError> {
    let plan = plan_monomorphic_specializations(source).map_err(MonomorphizationError::from)?;
    let draft = materialize_type_specializations(source, &plan);
    seal_monomorphic_lir(&draft)
}

fn seal_monomorphic_lir(
    draft: &TypeSpecializationDraft<'_>,
) -> Result<MonomorphicLIRProgram, MonomorphizationError> {
    // Revalidate the private draft before allocating any published identity.
    // Kernel signatures can be truthful at generic and specialization layers
    // while still requiring a runtime type the sealed native subset lacks.
    // Reject those calls explicitly and atomically at this boundary.
    //
    draft.assert_kernel_call_contracts();
    validate_kernel_runtime_readiness(draft)?;

    // Publication changes the owner of every surviving identity. Nominal and
    // function IDs are the outermost identity layers, so both complete sets
    // must exist before definitions, roots, calls, evidence targets, or
    // function bodies can be translated.
    //
    let raw = NEXT_MONOMORPHIC_PROGRAM_ID
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
            next.checked_add(1)
        })
        .expect("monomorphic LIR program identity space exhausted");
    let program_id = MonomorphicLIRProgramID(raw);
    let type_identities = MonomorphicTypeIdentityMap::predeclare(draft, program_id);
    let tuple_types = type_identities.seal_tuple_types(draft)?;
    let array_types = type_identities.seal_array_types(draft)?;
    let structural_types = type_identities.structural_types.clone();
    let function_ids = draft
        .functions
        .iter()
        .enumerate()
        .map(|(index, _)| MonomorphicLIRFunctionID::new(program_id, index))
        .collect::<Vec<_>>();
    let foreign_function_ids = draft
        .foreign_functions
        .iter()
        .enumerate()
        .map(|(index, _)| MonomorphicLIRForeignFunctionID::new(program_id, index))
        .collect::<Vec<_>>();
    let compiler_operation_ids = draft
        .compiler_operations
        .iter()
        .enumerate()
        .map(|(index, _)| MonomorphicLIRCompilerOperationID::new(program_id, index))
        .collect::<Vec<_>>();
    let foreign_symbol_contract_ids = draft
        .foreign_symbol_contracts
        .iter()
        .enumerate()
        .map(|(index, _)| MonomorphicLIRForeignSymbolContractID::new(program_id, index))
        .collect::<Vec<_>>();

    // Bodyless records are sealed before function bodies, each in its typed
    // arena order (all foreign declarations, then all compiler operations). The
    // separate external ledger below retains global cross-kind reachability
    // order. A pointer-shaped foreign signature therefore fails before any
    // partial program can be published.
    let foreign_symbol_contracts = draft
        .foreign_symbol_contracts
        .iter()
        .map(|contract| MonomorphicLIRForeignSymbolContract {
            id: foreign_symbol_contract_ids[contract.planned.index()],
            symbol: contract.contract.symbol().clone(),
            target_description: contract.contract.target_description(),
            calling_convention: contract.contract.calling_convention(),
            compatibility_signature: contract.contract.compatibility_signature().clone(),
        })
        .collect::<Vec<_>>();
    let foreign_functions = draft
        .foreign_functions
        .iter()
        .map(|foreign| {
            seal_foreign_function(
                draft,
                foreign,
                &type_identities,
                &foreign_function_ids,
                &foreign_symbol_contract_ids,
            )
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;
    let compiler_operations = draft
        .compiler_operations
        .iter()
        .map(|operation| {
            seal_compiler_operation(draft, operation, &type_identities, &compiler_operation_ids)
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;
    let reachable_external_callables = draft
        .external_callables
        .iter()
        .map(|callable| {
            seal_external_callable(
                draft,
                *callable,
                &foreign_function_ids,
                &compiler_operation_ids,
            )
        })
        .collect();

    let enum_definitions = draft
        .enums
        .iter()
        .map(|definition| seal_enum_definition(draft, definition, &type_identities))
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;
    let struct_definitions = draft
        .structs
        .iter()
        .map(|definition| seal_struct_definition(draft, definition, &type_identities))
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;
    let roots = draft
        .roots
        .iter()
        .map(|root| {
            let function = draft
                .function(*root)
                .expect("a draft root belongs to its type-specialization draft");
            function_ids[function.planned_instance.index()]
        })
        .collect();
    let functions = draft
        .functions
        .iter()
        .map(|function| {
            seal_function(
                draft,
                function,
                &type_identities,
                &function_ids,
                &foreign_function_ids,
                &compiler_operation_ids,
            )
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;

    let program = MonomorphicLIRProgram {
        id: program_id,
        target_description: draft.target_description,
        roots,
        tuple_types,
        array_types,
        structural_types,
        enum_definitions,
        struct_definitions,
        foreign_symbol_contracts,
        foreign_functions,
        compiler_operations,
        reachable_external_callables,
        functions,
    };
    program.assert_structural_invariants();
    Ok(program)
}

/// Seals one foreign declaration from closed draft types and source evidence.
fn seal_foreign_function(
    draft: &TypeSpecializationDraft<'_>,
    foreign: &TypeSpecializedForeignFunction,
    type_identities: &MonomorphicTypeIdentityMap,
    foreign_ids: &[MonomorphicLIRForeignFunctionID],
    symbol_ids: &[MonomorphicLIRForeignSymbolContractID],
) -> Result<MonomorphicLIRForeignFunction, MonomorphizationError> {
    let source = draft
        .source
        .foreign_function_declaration(foreign.source)
        .expect("a specialized foreign function retains its generic-LIR source");
    let span = match foreign.origin {
        crate::type_specialization::TypeSpecializedExternalCallableOrigin::Call {
            source_span,
            ..
        }
        | crate::type_specialization::TypeSpecializedExternalCallableOrigin::Evidence {
            source_span,
            ..
        } => source_span,
    }
    .or(Some(foreign.declaration_span));
    assert_eq!(foreign.parameters.len(), source.parameters().len());

    let logical_types = foreign
        .parameters
        .iter()
        .map(|parameter| match parameter.type_ {
            crate::type_specialization::TypeSpecializedForeignParameterType::Value(type_) => {
                seal_type(draft, type_identities, type_, span)
                    .map(MonomorphicLIRForeignParameterType::Value)
            }
            crate::type_specialization::TypeSpecializedForeignParameterType::ByteRegion(kind) => {
                Ok(MonomorphicLIRForeignParameterType::ByteRegion(kind))
            }
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;
    let parameters = source
        .parameters()
        .iter()
        .zip(&logical_types)
        .map(
            |(parameter, type_)| MonomorphicLIRForeignFunctionParameter {
                logical_ordinal: parameter.logical_ordinal(),
                external_label: parameter.external_label().map(str::to_owned),
                internal_name: parameter.internal_name().to_owned(),
                span: parameter.span(),
                external_label_span: parameter.external_label_span(),
                internal_name_span: parameter.internal_name_span(),
                type_span: parameter.type_span(),
                type_: *type_,
            },
        )
        .collect::<Vec<_>>();
    let signature_parameters = foreign
        .parameters
        .iter()
        .zip(&logical_types)
        .map(
            |(parameter, type_)| MonomorphicLIRForeignFunctionSignatureParameter {
                external_label: parameter.external_label.clone(),
                type_: *type_,
            },
        )
        .collect::<Vec<_>>();
    let result_type = seal_type(draft, type_identities, foreign.return_type, span)?;
    let symbol = draft
        .foreign_symbol_contract(foreign.linkage.symbol_contract)
        .expect("a specialized foreign linkage retains its canonical symbol contract");

    Ok(MonomorphicLIRForeignFunction {
        id: foreign_ids[foreign.planned.index()],
        display_name: foreign.display_name.clone(),
        code_block_index: source.code_block_index(),
        declaration_span: source.declaration_span(),
        name_span: source.name_span(),
        signature_span: source.signature_span(),
        terminator_span: source.terminator_span(),
        parameters: parameters.into_boxed_slice(),
        signature: MonomorphicLIRForeignFunctionSignature {
            parameters: signature_parameters.into_boxed_slice(),
            effects: foreign.effects,
            result_type,
        },
        linkage: MonomorphicLIRForeignLinkage {
            symbol_contract: symbol_ids[symbol.planned.index()],
            clause_span: foreign.linkage.clause_span,
            calling_convention_span: foreign.linkage.calling_convention_span,
            symbol_span: foreign.linkage.symbol_span,
        },
        abi_lowering_signature: foreign.abi_lowering_signature.clone(),
    })
}

/// Seals an authenticated compiler operation without consulting source spelling.
fn seal_scalar_outcome_evidence(
    draft: &TypeSpecializationDraft<'_>,
    operation: &TypeSpecializedCompilerOperation,
    identities: &MonomorphicTypeIdentityMap,
    evidence: GenericLIRScalarBoundaryOutcomeEvidence,
) -> MonomorphicLIRScalarBoundaryOutcomeEvidence {
    let result = draft
        .enum_definition_for_type(operation.return_type)
        .filter(|definition| definition.source == evidence.result_enum())
        .expect("a checked scalar result type retains its exact Result definition");
    let error = draft
        .enums
        .iter()
        .find(|definition| definition.source == evidence.integer_conversion_error_enum())
        .expect("a checked scalar result reaches its exact conversion-error definition");
    let case = |definition: &TypeSpecializedEnumDefinition, ordinal| {
        identities.get_enum_case(
            draft,
            TypeSpecializedEnumCaseID::new(definition.id, ordinal),
        )
    };
    let payload = |definition: &TypeSpecializedEnumDefinition, case_ordinal, slot_ordinal| {
        identities.get_enum_payload_slot(
            draft,
            TypeSpecializedEnumPayloadSlotID::new(
                TypeSpecializedEnumCaseID::new(definition.id, case_ordinal),
                slot_ordinal,
            ),
        )
    };
    MonomorphicLIRScalarBoundaryOutcomeEvidence {
        result_enum: identities.get_enum(result.id),
        success_case: case(result, evidence.success_case().ordinal()),
        success_payload: payload(
            result,
            evidence.success_case().ordinal(),
            evidence.success_payload().ordinal(),
        ),
        failure_case: case(result, evidence.failure_case().ordinal()),
        failure_payload: payload(
            result,
            evidence.failure_case().ordinal(),
            evidence.failure_payload().ordinal(),
        ),
        integer_conversion_error_enum: identities.get_enum(error.id),
        below_minimum_case: case(error, evidence.below_minimum_case().ordinal()),
        above_maximum_case: case(error, evidence.above_maximum_case().ordinal()),
    }
}

/// Seals the two domains after specialization has accepted the runtime signature.
fn seal_scalar_range_evidence(
    evidence: GenericLIRScalarBoundaryRangeEvidence,
) -> MonomorphicLIRScalarBoundaryRangeEvidence {
    let lower = |domain| match domain {
        GenericLIRScalarIntegerDomain::Byte => MonomorphicLIRScalarIntegerDomain::Byte,
        GenericLIRScalarIntegerDomain::Int32 => MonomorphicLIRScalarIntegerDomain::Int32,
        GenericLIRScalarIntegerDomain::LaceInt(layout) => {
            MonomorphicLIRScalarIntegerDomain::LaceInt(
                layout.expect("a reachable Lace Int endpoint has an audited layout"),
            )
        }
        GenericLIRScalarIntegerDomain::Target { carrier, layout } => {
            MonomorphicLIRScalarIntegerDomain::Target {
                carrier: match carrier {
                    GenericLIRTargetCarrier::CInt => MonomorphicLIRTargetIntegerType::CInt,
                    GenericLIRTargetCarrier::CSize => MonomorphicLIRTargetIntegerType::CSize,
                    GenericLIRTargetCarrier::POSIXSSize => {
                        MonomorphicLIRTargetIntegerType::POSIXSSize
                    }
                    GenericLIRTargetCarrier::CRawPointer => {
                        unreachable!("scalar range evidence excludes raw pointers")
                    }
                },
                layout,
            }
        }
    };
    MonomorphicLIRScalarBoundaryRangeEvidence {
        source: lower(evidence.source()),
        destination: lower(evidence.destination()),
    }
}

/// Seals an authenticated compiler operation without consulting source spelling.
fn seal_compiler_operation(
    draft: &TypeSpecializationDraft<'_>,
    operation: &TypeSpecializedCompilerOperation,
    type_identities: &MonomorphicTypeIdentityMap,
    compiler_operation_ids: &[MonomorphicLIRCompilerOperationID],
) -> Result<MonomorphicLIRCompilerOperation, MonomorphizationError> {
    let source = draft
        .source
        .compiler_operation_declaration(operation.source)
        .expect("a specialized compiler operation retains its authenticated source");
    let span = match operation.origin {
        crate::type_specialization::TypeSpecializedExternalCallableOrigin::Call {
            source_span,
            ..
        }
        | crate::type_specialization::TypeSpecializedExternalCallableOrigin::Evidence {
            source_span,
            ..
        } => source_span,
    }
    .or(Some(operation.declaration_span));
    let parameters = operation
        .parameters
        .iter()
        .map(|parameter| {
            Ok(MonomorphicLIRCompilerOperationParameter {
                external_label: parameter.external_label.clone(),
                type_: seal_type(draft, type_identities, parameter.type_, span)?,
            })
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;
    let kind = match operation.kind {
        crate::GenericLIRCompilerOperationKind::Target(
            crate::GenericLIRTargetOperationKind::CEqual,
        ) => MonomorphicLIRCompilerOperationKind::Target(MonomorphicLIRTargetOperationKind::CEqual),
        crate::GenericLIRCompilerOperationKind::ScalarBoundary(operation) => {
            MonomorphicLIRCompilerOperationKind::ScalarBoundary(match operation {
                crate::GenericLIRScalarBoundaryOperation::CoreInt32FromByte => {
                    MonomorphicLIRScalarBoundaryOperation::CoreInt32FromByte
                }
                crate::GenericLIRScalarBoundaryOperation::CoreByteFromInt32 => {
                    MonomorphicLIRScalarBoundaryOperation::CoreByteFromInt32
                }
                crate::GenericLIRScalarBoundaryOperation::CoreInt32FromLaceInt => {
                    MonomorphicLIRScalarBoundaryOperation::CoreInt32FromLaceInt
                }
                crate::GenericLIRScalarBoundaryOperation::CIntFromLaceInt => {
                    MonomorphicLIRScalarBoundaryOperation::CIntFromLaceInt
                }
                crate::GenericLIRScalarBoundaryOperation::CLaceIntFromCInt => {
                    MonomorphicLIRScalarBoundaryOperation::CLaceIntFromCInt
                }
                crate::GenericLIRScalarBoundaryOperation::CSizeFromLaceInt => {
                    MonomorphicLIRScalarBoundaryOperation::CSizeFromLaceInt
                }
                crate::GenericLIRScalarBoundaryOperation::CLaceIntFromCSize => {
                    MonomorphicLIRScalarBoundaryOperation::CLaceIntFromCSize
                }
                crate::GenericLIRScalarBoundaryOperation::POSIXSSizeFromLaceInt => {
                    MonomorphicLIRScalarBoundaryOperation::POSIXSSizeFromLaceInt
                }
                crate::GenericLIRScalarBoundaryOperation::POSIXLaceIntFromSSize => {
                    MonomorphicLIRScalarBoundaryOperation::POSIXLaceIntFromSSize
                }
            })
        }
    };
    let scalar_outcome = operation
        .scalar_outcome
        .map(|evidence| seal_scalar_outcome_evidence(draft, operation, type_identities, evidence));
    let scalar_range = operation.scalar_range.map(seal_scalar_range_evidence);

    Ok(MonomorphicLIRCompilerOperation {
        id: compiler_operation_ids[operation.planned.index()],
        environment_module_role: source.environment_module_role(),
        kind,
        declaration_span: source.declaration_span(),
        name_span: source.name_span(),
        signature_span: source.signature_span(),
        parameters,
        effects: operation.effects,
        result_type: seal_type(draft, type_identities, operation.return_type, span)?,
        scalar_outcome,
        scalar_range,
    })
}

/// Rehomes one draft-owned external identity into the sealed program.
fn seal_external_callable(
    draft: &TypeSpecializationDraft<'_>,
    callable: TypeSpecializedExternalCallable,
    foreign_ids: &[MonomorphicLIRForeignFunctionID],
    compiler_operation_ids: &[MonomorphicLIRCompilerOperationID],
) -> MonomorphicLIRExternalCallable {
    match callable {
        TypeSpecializedExternalCallable::ForeignFunction(id) => {
            let foreign = draft
                .foreign_function(id)
                .expect("the external ledger retains its specialized foreign identity");
            MonomorphicLIRExternalCallable::ForeignFunction(foreign_ids[foreign.planned.index()])
        }
        TypeSpecializedExternalCallable::CompilerOperation(id) => {
            let operation = draft
                .compiler_operation(id)
                .expect("the external ledger retains its specialized compiler-operation identity");
            MonomorphicLIRExternalCallable::CompilerOperation(
                compiler_operation_ids[operation.planned.index()],
            )
        }
    }
}

/// Seals one complete enum after all enum IDs are available.
///
/// The generic-LIR source inventory supplies deterministic presentation, but
/// exact source IDs select the specialized cases and slots. The seal therefore
/// cannot silently treat equal-length vectors as proof that their nominal
/// contents correspond.
fn seal_enum_definition(
    draft: &TypeSpecializationDraft<'_>,
    definition: &TypeSpecializedEnumDefinition,
    identities: &MonomorphicTypeIdentityMap,
) -> Result<MonomorphicLIREnumDefinition, MonomorphizationError> {
    let source = draft
        .source
        .enum_definition(definition.source)
        .expect("a specialized enum retains its generic-LIR source");
    assert_eq!(
        draft
            .enum_definition_for_type(definition.type_)
            .map(|resolved| resolved.id),
        Some(definition.id),
        "a specialized enum owns its exact closed type",
    );
    assert_eq!(definition.cases.len(), source.cases().len());
    let id = identities.get_enum(definition.id);
    let cases = source
        .cases()
        .iter()
        .map(|source_case| {
            let case = definition
                .cases
                .iter()
                .find(|case| case.source == source_case.id())
                .expect("a specialized enum retains every exact source case identity");
            assert_eq!(case.payload.len(), source_case.payload().len());
            let id = identities.get_enum_case(draft, case.id);
            let payload = source_case
                .payload()
                .iter()
                .map(|source_slot| {
                    let slot = case
                        .payload
                        .iter()
                        .find(|slot| slot.source == source_slot.id())
                        .expect(
                            "a specialized enum case retains every exact source payload identity",
                        );
                    Ok(MonomorphicLIREnumPayloadSlot {
                        id: identities.get_enum_payload_slot(draft, slot.id),
                        external_label: slot.external_label.clone(),
                        declaration_evidence_span: slot.declaration_evidence_span,
                        type_expression_span: slot.type_expression_span,
                        declared_type: seal_logical_type(
                            draft,
                            identities,
                            slot.declared_type,
                            Some(slot.type_expression_span),
                        )?,
                    })
                })
                .collect::<Result<Vec<_>, MonomorphizationError>>()?;
            Ok(MonomorphicLIREnumCase {
                id,
                name: case.name.clone(),
                source_span: case.source_span,
                name_span: case.name_span,
                payload,
            })
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;
    let runtime_possible_cases = definition
        .runtime_possible_cases
        .iter()
        .map(|case| identities.get_enum_case(draft, *case))
        .collect();
    Ok(MonomorphicLIREnumDefinition {
        id,
        display_name: declaration_name(draft.source, source.declaration())
            .unwrap_or("<anonymous>")
            .to_owned(),
        source_span: source.source_span(),
        indexed_case_count: source.cases().len(),
        cases,
        runtime_possible_cases,
        requires_runtime_layout: definition.requires_runtime_layout,
    })
}

/// Seals one complete nominal definition after every nominal ID is available.
fn seal_struct_definition(
    draft: &TypeSpecializationDraft<'_>,
    definition: &TypeSpecializedStructDefinition,
    identities: &MonomorphicTypeIdentityMap,
) -> Result<MonomorphicLIRStructDefinition, MonomorphizationError> {
    let source = draft
        .source
        .struct_definition(definition.source)
        .expect("a specialized nominal definition retains its generic-LIR source");
    assert_eq!(
        draft
            .struct_definition_for_type(definition.type_)
            .map(|resolved| resolved.id),
        Some(definition.id),
        "a specialized nominal definition owns its exact closed type"
    );
    assert_eq!(
        definition.fields.len(),
        source.fields().len(),
        "a specialized nominal definition retains every generic-LIR field"
    );
    let id = identities.get_struct(definition.id);
    let fields = definition
        .fields
        .iter()
        .zip(source.fields())
        .map(|(field, source_field)| {
            assert_eq!(
                field.source,
                source_field.id(),
                "a specialized stored field retains its exact generic-LIR source"
            );
            assert_eq!(source_field.name(), field.name);
            Ok(MonomorphicLIRStoredField {
                id: identities.get_field(draft, field.id),
                name: field.name.clone(),
                source_span: source_field.source_span(),
                type_: seal_logical_type(
                    draft,
                    identities,
                    field.declared_type,
                    Some(source_field.annotation_span()),
                )?,
                mutability: match field.mutability {
                    GenericLIRStoredFieldMutability::Immutable => {
                        MonomorphicLIRStoredFieldMutability::Immutable
                    }
                    GenericLIRStoredFieldMutability::Mutable => {
                        MonomorphicLIRStoredFieldMutability::Mutable
                    }
                },
            })
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;

    Ok(MonomorphicLIRStructDefinition {
        id,
        display_name: declaration_name(draft.source, source.declaration())
            .unwrap_or("<anonymous>")
            .to_owned(),
        source_span: source.source_span(),
        indexed_field_count: source.fields().len(),
        fields,
        requires_runtime_layout: definition.requires_runtime_layout,
    })
}

/// Program-wide relations shared while sealing one specialized function body.
///
/// Local block and value identities remain in a separate
/// `MonomorphicFunctionIdentityMap`. This context contains only the immutable
/// draft and predeclared program identities needed to seal types and calls.
struct MonomorphicBodySealingContext<'a, 'input> {
    draft: &'a TypeSpecializationDraft<'input>,
    type_identities: &'a MonomorphicTypeIdentityMap,
    function_ids: &'a [MonomorphicLIRFunctionID],
    foreign_ids: &'a [MonomorphicLIRForeignFunctionID],
    compiler_operation_ids: &'a [MonomorphicLIRCompilerOperationID],
}

/// Seals one type-specialized function under a fresh monomorphic identity.
///
/// Function metadata and closed evidence do not refer to local control-flow
/// entities. The body does, so this operation first predeclares its complete
/// block/value identity map and uses that map for every body record.
fn seal_function(
    draft: &TypeSpecializationDraft<'_>,
    function: &TypeSpecializedFunction,
    type_identities: &MonomorphicTypeIdentityMap,
    function_ids: &[MonomorphicLIRFunctionID],
    foreign_ids: &[MonomorphicLIRForeignFunctionID],
    compiler_operation_ids: &[MonomorphicLIRCompilerOperationID],
) -> Result<MonomorphicLIRFunction, MonomorphizationError> {
    // The planned-instance index aligns the independently predeclared function
    // identities with the draft's exact call and evidence targets.
    //
    let id = function_ids[function.planned_instance.index()];
    let planned = draft
        .plan
        .instance(function.planned_instance)
        .expect("a draft function retains its planned instance");
    let source_function = draft
        .source
        .function(function.template)
        .expect("a draft function retains its source template");
    let display_name = draft
        .source
        .declaration(source_function.declaration())
        .and_then(|declaration| draft.source.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
        .unwrap_or("<anonymous>")
        .to_owned();

    // Local identities must be complete before even the entry ID is sealed.
    // Signature types, evidence, and bodies can then be translated without
    // consulting source presentation order.
    //
    let identities = MonomorphicFunctionIdentityMap::predeclare(function, id);
    let function_span = function.source_span;
    let body_sealing = MonomorphicBodySealingContext {
        draft,
        type_identities,
        function_ids,
        foreign_ids,
        compiler_operation_ids,
    };

    let parameters = function
        .parameters
        .iter()
        .enumerate()
        .map(|(ordinal, parameter)| {
            Ok(MonomorphicLIRParameter {
                name: declaration_name(draft.source, parameter.source_declaration)
                    .map(str::to_owned)
                    .unwrap_or_else(|| format!("argument{ordinal}")),
                value: identities.get_value(parameter.value),
                passing_mode: parameter.passing_mode,
                type_: seal_type(draft, type_identities, parameter.type_, function_span)?,
            })
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;
    let logical_result_type = seal_type(
        draft,
        type_identities,
        function.logical_result_type,
        function_span,
    )?;
    let return_type = seal_type(draft, type_identities, function.return_type, function_span)?;
    let evidence = function
        .evidence
        .iter()
        .map(|evidence| MonomorphicLIRConformance {
            description: format_witness(draft.source, draft.plan, evidence.witness),
            requirement_targets: evidence
                .requirement_targets
                .iter()
                .map(|target| {
                    seal_specialized_callable(
                        draft,
                        *target,
                        function_ids,
                        foreign_ids,
                        compiler_operation_ids,
                    )
                })
                .collect(),
        })
        .collect();

    let blocks = function
        .blocks
        .iter()
        .map(|block| seal_block(&body_sealing, block, &identities, function_span))
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;

    Ok(MonomorphicLIRFunction {
        id,
        display_name,
        linkage_name: function.linkage_name.clone(),
        origin: seal_origin(planned.origin(), function_ids),
        source_span: function.source_span,
        effects: function.effects,
        evidence,
        parameters,
        logical_result_type,
        return_type,
        entry_block_id: identities.get_block(function.entry_block_id),
        blocks,
    })
}

/// Seals one block while preserving its presentation position and stable ID.
fn seal_block(
    body_sealing: &MonomorphicBodySealingContext<'_, '_>,
    block: &TypeSpecializedBlock,
    identities: &MonomorphicFunctionIdentityMap,
    function_span: Option<Span>,
) -> Result<MonomorphicLIRBlock, MonomorphizationError> {
    // A block parameter's type is already closed under this exact function
    // instance. Sealing admits only runtime types and preserves its value ID so
    // that incoming edge operands remain positionally meaningful.
    //
    let parameters = block
        .parameters
        .iter()
        .map(|parameter| {
            let span = parameter
                .source_span
                .or(block.source_span)
                .or(function_span);
            Ok(MonomorphicLIRBlockParameter {
                value: identities.get_value(parameter.value),
                type_: seal_type(
                    body_sealing.draft,
                    body_sealing.type_identities,
                    parameter.type_,
                    span,
                )?,
                source_span: parameter.source_span,
            })
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;

    let instructions = block
        .instructions
        .iter()
        .map(|instruction| {
            seal_instruction(
                body_sealing,
                instruction,
                identities,
                block.source_span.or(function_span),
            )
        })
        .collect::<Result<Vec<_>, MonomorphizationError>>()?;

    Ok(MonomorphicLIRBlock {
        id: identities.get_block(block.id),
        display_name: block.display_name.clone(),
        source_span: block.source_span,
        parameters,
        instructions,
        terminator: seal_terminator(body_sealing, &block.terminator, identities),
    })
}

/// Seals one source descriptor while preserving its storage discriminant.
fn seal_foreign_byte_region_source(
    body_sealing: &MonomorphicBodySealingContext<'_, '_>,
    source: crate::type_specialization::TypeSpecializedForeignByteRegionSource,
    identities: &MonomorphicFunctionIdentityMap,
    span: Option<Span>,
) -> Result<MonomorphicLIRForeignByteRegionSource, MonomorphizationError> {
    Ok(match source {
        crate::type_specialization::TypeSpecializedForeignByteRegionSource::ReadOnlyArray {
            array_type,
            value,
        } => MonomorphicLIRForeignByteRegionSource::ReadOnlyArray {
            array: body_sealing.type_identities.get_array(array_type.term()),
            value: identities.get_value(value),
        },
        crate::type_specialization::TypeSpecializedForeignByteRegionSource::ReadOnlyString {
            string_type,
            value,
        } => {
            assert_eq!(
                seal_type(
                    body_sealing.draft,
                    body_sealing.type_identities,
                    string_type,
                    span,
                )?,
                MonomorphicLIRType::String,
            );
            MonomorphicLIRForeignByteRegionSource::ReadOnlyString {
                value: identities.get_value(value),
            }
        }
        crate::type_specialization::TypeSpecializedForeignByteRegionSource::MutableArray {
            array_type,
            value,
        } => MonomorphicLIRForeignByteRegionSource::MutableArray {
            array: body_sealing.type_identities.get_array(array_type.term()),
            value: identities.get_value(value),
        },
    })
}

/// Seals one executable instruction and every identity that it references.
fn seal_instruction(
    body_sealing: &MonomorphicBodySealingContext<'_, '_>,
    instruction: &TypeSpecializedInstruction,
    identities: &MonomorphicFunctionIdentityMap,
    enclosing_span: Option<Span>,
) -> Result<MonomorphicLIRInstruction, MonomorphizationError> {
    let span = instruction.source_span.or(enclosing_span);
    let kind = match &instruction.kind {
        TypeSpecializedInstructionKind::UnitConstant => MonomorphicLIRInstructionKind::UnitConstant,
        TypeSpecializedInstructionKind::BooleanConstant(value) => {
            MonomorphicLIRInstructionKind::BooleanConstant(*value)
        }
        TypeSpecializedInstructionKind::IntegerConstant(value) => {
            MonomorphicLIRInstructionKind::IntegerConstant(*value)
        }
        TypeSpecializedInstructionKind::StringLiteral(value) => {
            validate_static_string_count(
                body_sealing.draft.target_description,
                value.utf8_code_unit_count(),
                span,
            )?;
            MonomorphicLIRInstructionKind::StringLiteral(value.clone())
        }
        TypeSpecializedInstructionKind::StringCodeUnitCount { operand } => {
            MonomorphicLIRInstructionKind::StringCodeUnitCount {
                operand: identities.get_value(*operand),
            }
        }
        TypeSpecializedInstructionKind::StringCodeUnit {
            operand,
            index,
            bounds_evidence,
        } => MonomorphicLIRInstructionKind::StringCodeUnit {
            operand: identities.get_value(*operand),
            index: identities.get_value(*index),
            bounds_evidence: *bounds_evidence,
        },
        TypeSpecializedInstructionKind::ConstructTuple { elements } => {
            MonomorphicLIRInstructionKind::ConstructTuple {
                elements: elements
                    .iter()
                    .map(|element| identities.get_value(*element))
                    .collect(),
            }
        }
        TypeSpecializedInstructionKind::ConstructArray { elements } => {
            MonomorphicLIRInstructionKind::ConstructArray {
                elements: elements
                    .iter()
                    .map(|element| identities.get_value(*element))
                    .collect(),
            }
        }
        TypeSpecializedInstructionKind::RepeatArray { element, count } => {
            MonomorphicLIRInstructionKind::RepeatArray {
                element: identities.get_value(*element),
                count: *count,
            }
        }
        TypeSpecializedInstructionKind::ArrayCount {
            array_type,
            evaluated_base,
        } => MonomorphicLIRInstructionKind::ArrayCount {
            array: body_sealing.type_identities.get_array(array_type.term()),
            evaluated_base: evaluated_base.map(|base| identities.get_value(base)),
        },
        TypeSpecializedInstructionKind::CheckArrayIndex {
            array_type,
            index,
            bounds_evidence,
        } => MonomorphicLIRInstructionKind::CheckArrayIndex {
            array: body_sealing.type_identities.get_array(array_type.term()),
            index: identities.get_value(*index),
            bounds_evidence: match bounds_evidence {
                TypeSpecializedArrayBoundsEvidence::KnownInBounds { index } => {
                    MonomorphicLIRArrayBoundsEvidence::KnownInBounds { index: *index }
                }
                TypeSpecializedArrayBoundsEvidence::RuntimeGuardRequired => {
                    MonomorphicLIRArrayBoundsEvidence::RuntimeGuardRequired
                }
            },
        },
        TypeSpecializedInstructionKind::CheckForeignByteRegionBounds {
            source,
            start,
            count,
            bounds_evidence,
        } => MonomorphicLIRInstructionKind::CheckForeignByteRegionBounds {
            source: seal_foreign_byte_region_source(
                body_sealing,
                *source,
                identities,
                span,
            )?,
            start: identities.get_value(*start),
            count: identities.get_value(*count),
            bounds_evidence: match bounds_evidence {
                crate::type_specialization::TypeSpecializedForeignByteRegionBoundsEvidence::KnownInBounds {
                    start,
                    count,
                } => MonomorphicLIRForeignByteRegionBoundsEvidence::KnownInBounds {
                    start: *start,
                    count: *count,
                },
                crate::type_specialization::TypeSpecializedForeignByteRegionBoundsEvidence::RuntimeGuardRequired => {
                    MonomorphicLIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired
                }
            },
        },
        TypeSpecializedInstructionKind::SelectArrayElement {
            array_type,
            base,
            checked_index,
        } => MonomorphicLIRInstructionKind::SelectArrayElement {
            array: body_sealing.type_identities.get_array(array_type.term()),
            base: identities.get_value(*base),
            checked_index: identities.get_value(*checked_index),
        },
        TypeSpecializedInstructionKind::UpdateArrayElements {
            array_type,
            base,
            updates,
        } => MonomorphicLIRInstructionKind::UpdateArrayElements {
            array: body_sealing.type_identities.get_array(array_type.term()),
            base: identities.get_value(*base),
            updates: updates
                .iter()
                .map(|update| MonomorphicLIRArrayElementUpdate {
                    checked_index: identities.get_value(update.checked_index),
                    value: identities.get_value(update.value),
                })
                .collect(),
        },
        TypeSpecializedInstructionKind::ProjectTupleElement { base, ordinal } => {
            MonomorphicLIRInstructionKind::ProjectTupleElement {
                base: identities.get_value(*base),
                ordinal: *ordinal,
            }
        }
        TypeSpecializedInstructionKind::UpdateTupleElement {
            base,
            ordinal,
            value,
        } => MonomorphicLIRInstructionKind::UpdateTupleElement {
            base: identities.get_value(*base),
            ordinal: *ordinal,
            value: identities.get_value(*value),
        },
        TypeSpecializedInstructionKind::ConstructStruct {
            constructor,
            initializers,
        } => MonomorphicLIRInstructionKind::ConstructStruct {
            constructor: body_sealing
                .type_identities
                .get_constructor(body_sealing.draft, *constructor),
            initializers: initializers
                .iter()
                .map(|initializer| MonomorphicLIRStructFieldInitializer {
                    field: body_sealing
                        .type_identities
                        .get_field(body_sealing.draft, initializer.field),
                    value: identities.get_value(initializer.value),
                })
                .collect(),
        },
        TypeSpecializedInstructionKind::ConstructEnumCase { case, initializers } => {
            MonomorphicLIRInstructionKind::ConstructEnumCase {
                case: body_sealing
                    .type_identities
                    .get_enum_case(body_sealing.draft, *case),
                initializers: initializers
                    .iter()
                    .map(|initializer| MonomorphicLIREnumPayloadInitializer {
                        slot: body_sealing
                            .type_identities
                            .get_enum_payload_slot(body_sealing.draft, initializer.slot),
                        value: identities.get_value(initializer.value),
                    })
                    .collect(),
            }
        }
        TypeSpecializedInstructionKind::ProjectField { base, field } => {
            MonomorphicLIRInstructionKind::ProjectField {
                base: identities.get_value(*base),
                field: body_sealing
                    .type_identities
                    .get_field(body_sealing.draft, *field),
            }
        }
        TypeSpecializedInstructionKind::UpdateField { base, field, value } => {
            MonomorphicLIRInstructionKind::UpdateField {
                base: identities.get_value(*base),
                field: body_sealing
                    .type_identities
                    .get_field(body_sealing.draft, *field),
                value: identities.get_value(*value),
            }
        }
        TypeSpecializedInstructionKind::Call {
            callable,
            arguments,
            authorization,
        } => MonomorphicLIRInstructionKind::Call {
            callable: seal_specialized_callable(
                body_sealing.draft,
                *callable,
                body_sealing.function_ids,
                body_sealing.foreign_ids,
                body_sealing.compiler_operation_ids,
            ),
            arguments: arguments
                .iter()
                .map(|argument| identities.get_value(*argument))
                .collect(),
            authorization: *authorization,
        },
        TypeSpecializedInstructionKind::ForeignCall {
            callable,
            arguments,
            authorization,
        } => MonomorphicLIRInstructionKind::ForeignCall {
            callable: seal_specialized_callable(
                body_sealing.draft,
                *callable,
                body_sealing.function_ids,
                body_sealing.foreign_ids,
                body_sealing.compiler_operation_ids,
            ),
            arguments: arguments
                .iter()
                .map(|argument| Ok(match argument {
                    crate::type_specialization::TypeSpecializedForeignCallArgument::Value(
                        value,
                    ) => MonomorphicLIRForeignCallArgument::Value(
                        identities.get_value(*value),
                    ),
                    crate::type_specialization::TypeSpecializedForeignCallArgument::ByteRegion(
                        region,
                    ) => MonomorphicLIRForeignCallArgument::ByteRegion(
                        MonomorphicLIRForeignByteRegionArgument {
                            source: seal_foreign_byte_region_source(
                                body_sealing,
                                region.source,
                                identities,
                                span,
                            )?,
                            start: identities.get_value(region.start),
                            count: identities.get_value(region.count),
                            bounds_check: identities.get_value(region.bounds_check),
                        },
                    ),
                }))
                .collect::<Result<Vec<_>, MonomorphizationError>>()?,
            authorization: *authorization,
        },
    };

    Ok(MonomorphicLIRInstruction {
        result: identities.get_value(instruction.result),
        result_type: seal_type(
            body_sealing.draft,
            body_sealing.type_identities,
            instruction.result_type,
            span,
        )?,
        source_span: instruction.source_span,
        kind,
    })
}

/// Seals one specialized callable as an exact monomorphic target.
fn seal_specialized_callable(
    draft: &TypeSpecializationDraft<'_>,
    callable: TypeSpecializedCallable,
    function_ids: &[MonomorphicLIRFunctionID],
    foreign_ids: &[MonomorphicLIRForeignFunctionID],
    compiler_operation_ids: &[MonomorphicLIRCompilerOperationID],
) -> MonomorphicLIRCallable {
    match callable {
        TypeSpecializedCallable::Function(target) => {
            let target = draft
                .function(target)
                .expect("a specialized call target belongs to its draft");
            MonomorphicLIRCallable::Function(function_ids[target.planned_instance.index()])
        }
        TypeSpecializedCallable::ForeignFunction(target) => {
            let target = draft
                .foreign_function(target)
                .expect("a specialized foreign call target belongs to its draft");
            MonomorphicLIRCallable::ForeignFunction(foreign_ids[target.planned.index()])
        }
        TypeSpecializedCallable::CompilerOperation(target) => {
            let target = draft
                .compiler_operation(target)
                .expect("a specialized compiler-operation call belongs to its draft");
            MonomorphicLIRCallable::CompilerOperation(
                compiler_operation_ids[target.planned.index()],
            )
        }
        TypeSpecializedCallable::KernelIntrinsic(intrinsic) => {
            MonomorphicLIRCallable::KernelIntrinsic(
                MonomorphicLIRKernelIntrinsic::from_generic_lir(intrinsic),
            )
        }
    }
}

/// Seals one mandatory final control-flow operation.
fn seal_terminator(
    body_sealing: &MonomorphicBodySealingContext<'_, '_>,
    terminator: &TypeSpecializedTerminator,
    identities: &MonomorphicFunctionIdentityMap,
) -> MonomorphicLIRTerminator {
    let kind = match &terminator.kind {
        TypeSpecializedTerminatorKind::Return(value) => {
            MonomorphicLIRTerminatorKind::Return(identities.get_value(*value))
        }
        TypeSpecializedTerminatorKind::Branch(destination) => {
            MonomorphicLIRTerminatorKind::Branch(identities.seal_destination(destination))
        }
        TypeSpecializedTerminatorKind::ConditionalBranch {
            condition,
            true_destination,
            false_destination,
        } => MonomorphicLIRTerminatorKind::ConditionalBranch {
            condition: identities.get_value(*condition),
            true_destination: identities.seal_destination(true_destination),
            false_destination: identities.seal_destination(false_destination),
        },
        TypeSpecializedTerminatorKind::SwitchEnum {
            scrutinee,
            case_groups,
        } => MonomorphicLIRTerminatorKind::SwitchEnum {
            scrutinee: identities.get_value(*scrutinee),
            case_groups: case_groups
                .iter()
                .map(|group| MonomorphicLIREnumSwitchCaseGroup {
                    cases: group
                        .cases
                        .iter()
                        .map(|case| {
                            body_sealing
                                .type_identities
                                .get_enum_case(body_sealing.draft, *case)
                        })
                        .collect(),
                    destination: identities.seal_enum_switch_destination(
                        &group.destination,
                        body_sealing.draft,
                        body_sealing.type_identities,
                    ),
                })
                .collect(),
        },
        TypeSpecializedTerminatorKind::Unreachable { source } => {
            MonomorphicLIRTerminatorKind::Unreachable {
                source: identities.get_value(*source),
            }
        }
        TypeSpecializedTerminatorKind::Trap => MonomorphicLIRTerminatorKind::Trap,
    };

    MonomorphicLIRTerminator {
        source_span: terminator.source_span,
        kind,
    }
}

// Aggregate type identities must exist as one complete program-owned layer
// before a definition closes its children or a function closes its signature.
// Nominal references resolve through the draft's plan-backed definition index;
// structural tuples and Arrays resolve through their canonical closed terms.
// The combined structural ledger proves mixed child-before-parent ordering,
// while each kind retains its own compact arena. No path reconstructs identity
// from an equal-looking field or element sequence.
struct MonomorphicTypeIdentityMap {
    enums: HashMap<TypeSpecializedEnumID, MonomorphicLIREnumID>,
    structs: HashMap<TypeSpecializedStructID, MonomorphicLIRStructID>,
    tuples: HashMap<CanonicalSpecializationTermID, MonomorphicLIRTupleID>,
    tuple_terms: Vec<CanonicalSpecializationTermID>,
    arrays: HashMap<CanonicalSpecializationTermID, MonomorphicLIRArrayID>,
    array_terms: Vec<CanonicalSpecializationTermID>,
    structural_types: Vec<MonomorphicLIRStructuralType>,
}

/// Proves the planner's cross-kind structural topological order.
fn assert_structural_child_predeclared(
    draft: &TypeSpecializationDraft<'_>,
    child: CanonicalSpecializationTermID,
    tuples: &HashMap<CanonicalSpecializationTermID, MonomorphicLIRTupleID>,
    arrays: &HashMap<CanonicalSpecializationTermID, MonomorphicLIRArrayID>,
) {
    match draft
        .plan
        .term(child)
        .expect("a structural child term belongs to its plan")
        .kind()
    {
        CanonicalSpecializationTermKind::TupleType { .. } => assert!(
            tuples.contains_key(&child),
            "a canonical tuple child precedes its parent shape"
        ),
        CanonicalSpecializationTermKind::ArrayType { .. } => assert!(
            arrays.contains_key(&child),
            "a canonical Array child precedes its parent shape"
        ),
        _ => {}
    }
}

/// Extracts the planner-proven nonnegative count without host-size narrowing.
fn closed_array_count(
    draft: &TypeSpecializationDraft<'_>,
    count: CanonicalSpecializationTermID,
) -> i128 {
    let term = draft
        .plan
        .term(count)
        .expect("a closed Array count belongs to its specialization plan");
    let CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::SignedInteger {
        value,
        ..
    }) = term.kind()
    else {
        panic!("the specialization planner closes every runtime Array count")
    };
    assert!(*value >= 0, "a sealed Array count is nonnegative");
    *value
}

impl MonomorphicTypeIdentityMap {
    /// Predeclares the complete reachable aggregate type arena under the new owner.
    fn predeclare(
        draft: &TypeSpecializationDraft<'_>,
        output_program: MonomorphicLIRProgramID,
    ) -> Self {
        let mut enums = HashMap::new();
        for (index, definition) in draft.enums.iter().enumerate() {
            assert_eq!(
                definition.planned_instance.index(),
                index,
                "type-specialized enum presentation follows planned arena order",
            );
            let output = MonomorphicLIREnumID::new(output_program, index);
            assert!(
                enums.insert(definition.id, output).is_none(),
                "a type-specialized enum identity is declared once",
            );
        }
        let mut structs = HashMap::new();
        for (index, definition) in draft.structs.iter().enumerate() {
            assert_eq!(
                definition.planned_instance.index(),
                index,
                "type-specialized nominal presentation follows planned arena order"
            );
            let output = MonomorphicLIRStructID::new(output_program, index);
            assert!(
                structs.insert(definition.id, output).is_none(),
                "a type-specialized nominal identity is declared once"
            );
        }
        // The planner records tuple and Array shapes in one child-before-parent
        // order. Kind-local IDs keep focused APIs, while the combined ledger
        // remains the authority for mixed structural layout dependencies.
        let mut tuples = HashMap::new();
        let mut tuple_terms = Vec::new();
        let mut arrays = HashMap::new();
        let mut array_terms = Vec::new();
        let mut structural_types = Vec::new();
        for term_id in draft.plan.structural_types() {
            let term = draft
                .plan
                .term(*term_id)
                .expect("a structural registry entry belongs to its plan");
            let structural = match term.kind() {
                CanonicalSpecializationTermKind::TupleType { elements } => {
                    for element in elements {
                        assert_structural_child_predeclared(draft, *element, &tuples, &arrays);
                    }
                    let output = MonomorphicLIRTupleID::new(output_program, tuple_terms.len());
                    assert!(
                        tuples.insert(term.id(), output).is_none(),
                        "one canonical tuple term receives one monomorphic identity"
                    );
                    tuple_terms.push(term.id());
                    MonomorphicLIRStructuralType::Tuple(output)
                }
                CanonicalSpecializationTermKind::ArrayType { element, .. } => {
                    assert_structural_child_predeclared(draft, *element, &tuples, &arrays);
                    let output = MonomorphicLIRArrayID::new(output_program, array_terms.len());
                    assert!(
                        arrays.insert(term.id(), output).is_none(),
                        "one canonical Array term receives one monomorphic identity"
                    );
                    array_terms.push(term.id());
                    MonomorphicLIRStructuralType::Array(output)
                }
                _ => panic!("the structural registry contains only tuple and Array types"),
            };
            structural_types.push(structural);
        }
        Self {
            enums,
            structs,
            tuples,
            tuple_terms,
            arrays,
            array_terms,
            structural_types,
        }
    }

    /// Seals tuple descriptors after every structural and nominal ID exists.
    fn seal_tuple_types(
        &self,
        draft: &TypeSpecializationDraft<'_>,
    ) -> Result<Vec<MonomorphicLIRTupleType>, MonomorphizationError> {
        self.tuple_terms
            .iter()
            .map(|term_id| {
                let term = draft
                    .plan
                    .term(*term_id)
                    .expect("a tuple registry term belongs to its specialization plan");
                let CanonicalSpecializationTermKind::TupleType { elements } = term.kind() else {
                    unreachable!("the tuple registry contains only tuple terms")
                };
                assert!(!elements.is_empty());
                let elements = elements
                    .iter()
                    .map(|element| {
                        seal_logical_type(draft, self, TypeSpecializedType::new(*element), None)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(MonomorphicLIRTupleType {
                    id: self.get_tuple(*term_id),
                    elements,
                    requires_runtime_layout: draft
                        .plan
                        .structural_type_requires_runtime_layout(*term_id),
                })
            })
            .collect()
    }

    /// Seals compact Array descriptors after every logical child ID exists.
    fn seal_array_types(
        &self,
        draft: &TypeSpecializationDraft<'_>,
    ) -> Result<Vec<MonomorphicLIRArrayType>, MonomorphizationError> {
        self.array_terms
            .iter()
            .map(|term_id| {
                let term = draft
                    .plan
                    .term(*term_id)
                    .expect("an Array registry term belongs to its specialization plan");
                let CanonicalSpecializationTermKind::ArrayType { count, element } = term.kind()
                else {
                    unreachable!("the Array registry contains only Array terms")
                };
                let count = closed_array_count(draft, *count);
                Ok(MonomorphicLIRArrayType {
                    id: self.get_array(*term_id),
                    count,
                    element: seal_logical_type(
                        draft,
                        self,
                        TypeSpecializedType::new(*element),
                        None,
                    )?,
                    requires_runtime_layout: draft
                        .plan
                        .structural_type_requires_runtime_layout(*term_id),
                })
            })
            .collect()
    }

    fn get_enum(&self, source: TypeSpecializedEnumID) -> MonomorphicLIREnumID {
        *self
            .enums
            .get(&source)
            .expect("every specialized enum reference names a declared enum")
    }

    fn find_enum_for_type(
        &self,
        draft: &TypeSpecializationDraft<'_>,
        type_: TypeSpecializedType,
    ) -> Option<MonomorphicLIREnumID> {
        let definition = draft.enum_definition_for_type(type_)?;
        Some(self.get_enum(definition.id))
    }

    fn get_enum_case(
        &self,
        draft: &TypeSpecializationDraft<'_>,
        source: TypeSpecializedEnumCaseID,
    ) -> MonomorphicLIREnumCaseID {
        draft
            .enum_case(source)
            .expect("a specialized enum case names one exact case");
        MonomorphicLIREnumCaseID::new(self.get_enum(source.enumeration()), source.ordinal())
    }

    fn get_enum_payload_slot(
        &self,
        draft: &TypeSpecializationDraft<'_>,
        source: TypeSpecializedEnumPayloadSlotID,
    ) -> MonomorphicLIREnumPayloadSlotID {
        draft
            .enum_payload_slot(source)
            .expect("a specialized enum payload slot names one exact position");
        MonomorphicLIREnumPayloadSlotID::new(
            self.get_enum_case(draft, source.case()),
            source.ordinal(),
        )
    }

    /// Resolves one predeclared specialized nominal identity exactly.
    fn get_struct(&self, source: TypeSpecializedStructID) -> MonomorphicLIRStructID {
        *self
            .structs
            .get(&source)
            .expect("every specialized nominal reference names a declared struct")
    }

    /// Finds the exact nominal identity planned for one closed runtime type.
    ///
    /// The plan's closed type-to-instance relation is authoritative for both
    /// direct and applied nominal types. This lookup deliberately does not
    /// recover an instance from a source struct ID, field shape, or display
    /// name: unrelated canonical terms return `None`.
    fn find_struct_for_type(
        &self,
        draft: &TypeSpecializationDraft<'_>,
        type_: TypeSpecializedType,
    ) -> Option<MonomorphicLIRStructID> {
        let definition = draft.struct_definition_for_type(type_)?;
        Some(self.get_struct(definition.id))
    }

    /// Resolves one canonical structural term to its predeclared tuple identity.
    fn get_tuple(&self, source: CanonicalSpecializationTermID) -> MonomorphicLIRTupleID {
        *self
            .tuples
            .get(&source)
            .expect("every closed runtime tuple type has a predeclared identity")
    }

    /// Resolves one canonical structural term to its predeclared Array identity.
    fn get_array(&self, source: CanonicalSpecializationTermID) -> MonomorphicLIRArrayID {
        *self
            .arrays
            .get(&source)
            .expect("every closed Array type has a predeclared identity")
    }

    /// Resolves a constructor only after proving its source definition exists.
    fn get_constructor(
        &self,
        draft: &TypeSpecializationDraft<'_>,
        source: TypeSpecializedStructConstructorID,
    ) -> MonomorphicLIRStructConstructorID {
        draft
            .struct_definition(source.structure())
            .expect("a specialized constructor names its draft-owned definition");
        MonomorphicLIRStructConstructorID::new(self.get_struct(source.structure()))
    }

    /// Translates a field after checking its exact source owner and ordinal.
    fn get_field(
        &self,
        draft: &TypeSpecializationDraft<'_>,
        source: TypeSpecializedFieldID,
    ) -> MonomorphicLIRFieldID {
        draft
            .stored_field(source)
            .expect("a specialized field reference names one exact stored field");
        MonomorphicLIRFieldID::new(self.get_struct(source.structure()), source.ordinal())
    }
}

// Sealing changes the owner of every block and value identity. Deriving an
// output identity at each use site would appear simple because stable indices
// are preserved, but it would fail to prove that the referenced source entity
// was actually declared in this function. A complete inventory makes the
// translation both order-independent and exact: definitions are inserted once
// before body traversal, and every entry, edge, operand, and result performs a
// checked lookup against that inventory.
//
struct MonomorphicFunctionIdentityMap {
    source_function: TypeSpecializedFunctionID,
    output_function: MonomorphicLIRFunctionID,
    blocks: HashMap<TypeSpecializedBlockID, MonomorphicLIRBlockID>,
    values: HashMap<TypeSpecializedValueID, MonomorphicLIRValueID>,
}

impl MonomorphicFunctionIdentityMap {
    /// Predeclares every identity that can be referenced by a function body.
    ///
    /// Function parameters, block parameters, and instruction results comprise
    /// all SSA definitions in the type-specialized representation. Inventorying
    /// all three categories before translation admits forward references at
    /// control-flow edges without weakening exact owner checking.
    fn predeclare(
        source: &TypeSpecializedFunction,
        output_function: MonomorphicLIRFunctionID,
    ) -> Self {
        let mut identities = Self {
            source_function: source.id,
            output_function,
            blocks: HashMap::new(),
            values: HashMap::new(),
        };

        // Block identity is a separate namespace from values, but both are
        // complete before either one can appear on an edge.
        //
        for block in &source.blocks {
            identities.predeclare_block(block.id);
        }

        // All SSA definition categories share one function-owned value
        // namespace. Duplicate indices therefore fail at inventory time rather
        // than aliasing silently during body translation.
        //
        for parameter in &source.parameters {
            identities.predeclare_value(parameter.value);
        }
        for block in &source.blocks {
            for parameter in &block.parameters {
                identities.predeclare_value(parameter.value);
            }
            for instruction in &block.instructions {
                identities.predeclare_value(instruction.result);
            }
        }

        identities
    }

    /// Adds one specialized block while preserving its stable source index.
    fn predeclare_block(&mut self, source: TypeSpecializedBlockID) {
        assert_eq!(
            source.function(),
            self.source_function,
            "a sealed block originates in the specialized function being copied"
        );
        let output = MonomorphicLIRBlockID::new(self.output_function, source.index());
        assert!(
            self.blocks.insert(source, output).is_none(),
            "a type-specialized block identity is declared once"
        );
    }

    /// Adds one source definition while preserving its stable value index.
    fn predeclare_value(&mut self, source: TypeSpecializedValueID) {
        assert_eq!(
            source.function(),
            self.source_function,
            "a sealed SSA definition originates in the specialized function being copied"
        );
        let output = MonomorphicLIRValueID::new(self.output_function, source.index());
        assert!(
            self.values.insert(source, output).is_none(),
            "a type-specialized SSA value is defined once"
        );
    }

    /// Returns the exact monomorphic block declared for a specialized block.
    fn get_block(&self, source: TypeSpecializedBlockID) -> MonomorphicLIRBlockID {
        *self
            .blocks
            .get(&source)
            .expect("every specialized block reference names a declared block")
    }

    /// Returns the exact monomorphic value declared for a specialized value.
    fn get_value(&self, source: TypeSpecializedValueID) -> MonomorphicLIRValueID {
        *self
            .values
            .get(&source)
            .expect("every specialized value reference names a declared SSA definition")
    }

    /// Seals an ordinary edge through the block/value identity inventory.
    fn seal_destination(
        &self,
        source: &TypeSpecializedBranchDestination,
    ) -> MonomorphicLIRBranchDestination {
        MonomorphicLIRBranchDestination {
            target: self.get_block(source.target),
            incoming: source
                .incoming
                .iter()
                .map(|incoming| {
                    let TypeSpecializedIncomingOperand::Value(value) = incoming else {
                        panic!("an ordinary specialized edge cannot produce an enum payload")
                    };
                    MonomorphicLIRIncomingOperand::Value(self.get_value(*value))
                })
                .collect(),
        }
    }

    /// Seals an enum-switch edge while retaining logical payload identity.
    fn seal_enum_switch_destination(
        &self,
        source: &TypeSpecializedBranchDestination,
        draft: &TypeSpecializationDraft<'_>,
        type_identities: &MonomorphicTypeIdentityMap,
    ) -> MonomorphicLIRBranchDestination {
        MonomorphicLIRBranchDestination {
            target: self.get_block(source.target),
            incoming: source
                .incoming
                .iter()
                .map(|incoming| match incoming {
                    TypeSpecializedIncomingOperand::Value(value) => {
                        MonomorphicLIRIncomingOperand::Value(self.get_value(*value))
                    }
                    TypeSpecializedIncomingOperand::Payload(slot) => {
                        MonomorphicLIRIncomingOperand::Payload(
                            type_identities.get_enum_payload_slot(draft, *slot),
                        )
                    }
                })
                .collect(),
        }
    }
}

fn seal_origin(
    origin: PlannedFunctionOrigin,
    functions: &[MonomorphicLIRFunctionID],
) -> MonomorphicLIRFunctionOrigin {
    match origin {
        PlannedFunctionOrigin::Root { source_span, .. } => {
            MonomorphicLIRFunctionOrigin::Root { source_span }
        }
        PlannedFunctionOrigin::Call {
            caller,
            source_span,
            ..
        } => MonomorphicLIRFunctionOrigin::Call {
            caller: functions[caller.index()],
            source_span,
        },
        PlannedFunctionOrigin::Evidence {
            consumer,
            source_span,
            ..
        } => MonomorphicLIRFunctionOrigin::Evidence {
            consumer: functions[consumer.index()],
            source_span,
        },
    }
}

/// Seals one closed logical type into the monomorphic runtime vocabulary.
///
/// A generic template may validly use a symbolic runtime type. This boundary
/// turns the supported target carriers and recursive pointer applications into
/// closed logical types without choosing their physical layout. `Int` is the
/// exception for which specialization planning has already proved that the
/// selected target publishes its optional Lace data-layout capability:
/// semantic runtime readiness is logical and target-independent, while a
/// sealed native program promises every admitted carrier has target evidence.
/// Semantic checking has already restricted
/// `C.Ptr<T>` to the inductive foreign-object subset, so publication can
/// flatten that closed chain as a structural invariant rather than performing
/// another user-language validity check.
///
fn seal_type(
    draft: &TypeSpecializationDraft<'_>,
    type_identities: &MonomorphicTypeIdentityMap,
    type_: TypeSpecializedType,
    span: Option<Span>,
) -> Result<MonomorphicLIRType, MonomorphizationError> {
    seal_type_with_runtime_capability(draft, type_identities, type_, span, true)
}

/// Seals type metadata without claiming that its physical carrier is needed.
///
/// Complete enum payloads and structural descriptors retain logical child
/// types even when no runtime path can store them. Most notably,
/// `Array<0, T>` names `T` while introducing no physical dependency on its
/// layout. Keeping this entry point separate from [`seal_type`] prevents
/// metadata publication from accidentally strengthening target requirements.
fn seal_logical_type(
    draft: &TypeSpecializationDraft<'_>,
    type_identities: &MonomorphicTypeIdentityMap,
    type_: TypeSpecializedType,
    span: Option<Span>,
) -> Result<MonomorphicLIRType, MonomorphizationError> {
    seal_type_with_runtime_capability(draft, type_identities, type_, span, false)
}

/// Implements logical sealing with an explicit physical-capability contract.
fn seal_type_with_runtime_capability(
    draft: &TypeSpecializationDraft<'_>,
    type_identities: &MonomorphicTypeIdentityMap,
    type_: TypeSpecializedType,
    span: Option<Span>,
    requires_runtime_capability: bool,
) -> Result<MonomorphicLIRType, MonomorphizationError> {
    let term = draft
        .plan
        .term(type_.term())
        .expect("a specialized runtime type belongs to its plan");

    // A planned nominal instance may be represented by a direct nominal term
    // or by a closed generic application. Resolve both through the exact plan
    // key before interpreting the remaining structural runtime vocabulary.
    //
    if let Some(enumeration) = type_identities.find_enum_for_type(draft, type_) {
        return Ok(MonomorphicLIRType::Enum(enumeration));
    }
    if let Some(structure) = type_identities.find_struct_for_type(draft, type_) {
        return Ok(MonomorphicLIRType::Struct(structure));
    }

    match term.kind() {
        CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::BuiltinType(
            GenericLIRBuiltinType::Bool,
        )) => Ok(MonomorphicLIRType::Bool),
        CanonicalSpecializationTermKind::Concrete(
            CanonicalSpecializationValue::CoreScalarType(crate::GenericLIRCoreScalar::Byte),
        ) => Ok(MonomorphicLIRType::Byte),
        CanonicalSpecializationTermKind::Concrete(
            CanonicalSpecializationValue::CoreStringType,
        ) => Ok(MonomorphicLIRType::String),
        CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::BuiltinType(
            GenericLIRBuiltinType::Int,
        )) => {
            if requires_runtime_capability {
                assert!(
                    draft.target_description.lace_data_layout().is_some(),
                    "planned runtime Int has target-authenticated Lace data-layout evidence",
                );
            }
            Ok(MonomorphicLIRType::Int)
        }
        CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::BuiltinType(
            GenericLIRBuiltinType::Int32,
        )) => Ok(MonomorphicLIRType::Int32),
        CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::BuiltinType(
            GenericLIRBuiltinType::Unit,
        )) => Ok(MonomorphicLIRType::Unit),
        CanonicalSpecializationTermKind::Concrete(
            CanonicalSpecializationValue::TargetCarrierType(carrier),
        ) => match carrier {
            crate::GenericLIRTargetCarrier::CInt => Ok(MonomorphicLIRType::TargetInteger(
                MonomorphicLIRTargetIntegerType::CInt,
            )),
            crate::GenericLIRTargetCarrier::CSize => Ok(MonomorphicLIRType::TargetInteger(
                MonomorphicLIRTargetIntegerType::CSize,
            )),
            crate::GenericLIRTargetCarrier::POSIXSSize => Ok(
                MonomorphicLIRType::TargetInteger(
                    MonomorphicLIRTargetIntegerType::POSIXSSize,
                ),
            ),
            crate::GenericLIRTargetCarrier::CRawPointer => Ok(
                MonomorphicLIRType::TargetPointer(MonomorphicLIRTargetPointerType::CRawPointer),
            ),
        },
        CanonicalSpecializationTermKind::TargetPointerType {
            constructor,
            pointee,
        } => Ok(MonomorphicLIRType::TargetPointer(
            MonomorphicLIRTargetPointerType::CPtr(seal_c_pointer_type(
                draft,
                *constructor,
                *pointee,
            )),
        )),
        CanonicalSpecializationTermKind::TupleType { elements } => {
            assert!(
                !elements.is_empty(),
                "the empty structural product seals as canonical Unit"
            );
            Ok(MonomorphicLIRType::Tuple(
                type_identities.get_tuple(type_.term()),
            ))
        }
        CanonicalSpecializationTermKind::ArrayType { .. } => Ok(MonomorphicLIRType::Array(
            type_identities.get_array(type_.term()),
        )),
        CanonicalSpecializationTermKind::Concrete(
            CanonicalSpecializationValue::NominalStructType(_),
        ) => panic!("a reachable direct nominal type has one exact planned instance"),
        CanonicalSpecializationTermKind::Concrete(
            CanonicalSpecializationValue::NominalEnumType(_),
        ) => panic!("a reachable direct enum type has one exact planned instance"),
        CanonicalSpecializationTermKind::FunctionType { .. } => Err(readiness_error(
            "monomorphic LIR does not support first-class function values yet",
            "this runtime use of a function type requires function-value representation and ABI lowering",
            span,
        )),
        _ => Err(readiness_error(
            "monomorphic LIR cannot represent this logical runtime type",
            "this runtime type is outside the sealed logical runtime subset",
            span,
        )),
    }
}

/// Seals one authenticated `C.Ptr<T>` term as a compact structural chain.
///
/// Each recursive step consumes exactly one authenticated constructor
/// application. The final case must be one of the foreign-object carriers that
/// semantic checking admitted as a pointee. Reaching any other canonical term
/// would mean an earlier compiler phase published invalid checked meaning, so
/// those cases are structural invariant failures rather than source
/// diagnostics.
///
fn seal_c_pointer_type(
    draft: &TypeSpecializationDraft<'_>,
    constructor: crate::GenericLIRTargetPointerConstructorDeclarationID,
    pointee: CanonicalSpecializationTermID,
) -> MonomorphicLIRCPointerType {
    let constructor = draft
        .source
        .target_pointer_constructor_declaration(constructor)
        .expect("closed target pointers retain authenticated source metadata");
    assert_eq!(
        constructor.kind(),
        crate::GenericLIRTargetPointerConstructorKind::CPtr,
        "the sealed target-pointer subset contains only authenticated C.Ptr applications",
    );

    let pointee = draft
        .plan
        .term(pointee)
        .expect("a closed C.Ptr pointee belongs to its specialization plan");
    match pointee.kind() {
        CanonicalSpecializationTermKind::Concrete(
            CanonicalSpecializationValue::TargetCarrierType(carrier),
        ) => MonomorphicLIRCPointerType::from_base_type(monomorphic_c_pointer_base_type(*carrier)),
        CanonicalSpecializationTermKind::TargetPointerType {
            constructor,
            pointee,
        } => seal_c_pointer_type(draft, *constructor, *pointee).with_outer_application(),
        _ => panic!(
            "an authenticated closed C.Ptr pointee is recursively a target-owned foreign object"
        ),
    }
}

/// Maps one terminal target carrier into the exact C pointer-pointee subset.
///
fn monomorphic_c_pointer_base_type(
    carrier: crate::GenericLIRTargetCarrier,
) -> MonomorphicLIRCPointerBaseType {
    match carrier {
        crate::GenericLIRTargetCarrier::CInt => {
            MonomorphicLIRCPointerBaseType::TargetInteger(MonomorphicLIRTargetIntegerType::CInt)
        }
        crate::GenericLIRTargetCarrier::CSize => {
            MonomorphicLIRCPointerBaseType::TargetInteger(MonomorphicLIRTargetIntegerType::CSize)
        }
        crate::GenericLIRTargetCarrier::POSIXSSize => {
            MonomorphicLIRCPointerBaseType::TargetInteger(
                MonomorphicLIRTargetIntegerType::POSIXSSize,
            )
        }
        crate::GenericLIRTargetCarrier::CRawPointer => MonomorphicLIRCPointerBaseType::CRawPointer,
    }
}

fn readiness_error(
    message: impl Into<String>,
    label: impl Into<String>,
    span: Option<Span>,
) -> MonomorphizationError {
    MonomorphizationError {
        diagnostics: vec![Diagnostic::new(
            Severity::Error,
            message,
            Label::new(
                span.expect("reachable monomorphic LIR has a diagnostic anchor"),
                label,
            ),
        )],
    }
}

/// Rejects a descriptor count that the selected Lace `Int` cannot carry.
///
/// This is a structured monomorphization readiness check rather than an LLVM
/// cast or assertion: no sealed graph or partial native module is published
/// when the host `usize` range exceeds the selected language integer range.
fn validate_static_string_count(
    target: TargetDescription,
    count: usize,
    span: Option<Span>,
) -> Result<(), MonomorphizationError> {
    let Some(layout) = target.lace_data_layout() else {
        return Err(readiness_error(
            "native String storage requires an audited Lace data layout",
            "this reachable String value needs a target representation for its explicit count",
            span,
        ));
    };
    let count = i128::try_from(count).expect("every host usize fits i128");
    if !layout.int().contains_i128(count) {
        return Err(readiness_error(
            "a static String is too large for the selected Lace Int representation",
            "this literal's explicit UTF-8 code-unit count cannot be represented on the selected target",
            span,
        ));
    }
    Ok(())
}

fn declaration_name(
    program: &GenericLIRProgram,
    id: crate::GenericLIRDeclarationID,
) -> Option<&str> {
    program
        .declaration(id)
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
}
