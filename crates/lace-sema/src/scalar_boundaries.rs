//! Semantic identity for the explicit integer scalar-boundary operations.
//!
//! Lace keeps `Byte`, `Int32`, target-selected `Int`, and C/POSIX integer
//! carriers logically distinct. Each explicit crossing has a module-owned
//! operation. Core and target components declare their operations using
//! distinct source claim forms. Authentication checks their provenance and
//! signatures, then assigns each operation a closed identity from
//! [`ScalarBoundaryOperation`].
//!
//! The operation identity records checked meaning rather than implementation.
//! It carries no LLVM width and creates no foreign symbol. Later LIR preserves
//! this closed case plus exact nominal outcome evidence so native lowering can
//! perform the selected check without rediscovering a name or enum case.

use lace_source::Span;

use crate::modules::EnvironmentModuleRole;
use crate::{
    CallableSignature, CompilerOperation, CompilerOperationID, DeclRef, EnumCaseID,
    EnumCasePayloadSlotID, EnumID, ModuleID, SemanticProgramID,
};

/// Closed meaning of one explicit integer scalar-boundary operation.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ScalarBoundaryOperation {
    /// Total exact observation from `Core.Byte` to `Int32`.
    CoreInt32FromByte,
    /// Checked construction of `Core.Byte` from `Int32`.
    CoreByteFromInt32,
    /// Checked conversion from Lace `Int` to `Int32`.
    CoreInt32FromLaceInt,
    /// Checked construction of `C.Int` from Lace `Int`.
    CIntFromLaceInt,
    /// Checked construction of Lace `Int` from `C.Int`.
    CLaceIntFromCInt,
    /// Checked construction of `C.Size` from Lace `Int`.
    CSizeFromLaceInt,
    /// Checked construction of Lace `Int` from `C.Size`.
    CLaceIntFromCSize,
    /// Checked construction of `POSIX.SSize` from Lace `Int`.
    POSIXSSizeFromLaceInt,
    /// Checked construction of Lace `Int` from `POSIX.SSize`.
    POSIXLaceIntFromSSize,
}

impl ScalarBoundaryOperation {
    /// Complete operation inventory in stable compiler order.
    pub const ALL: [Self; 9] = [
        Self::CoreInt32FromByte,
        Self::CoreByteFromInt32,
        Self::CoreInt32FromLaceInt,
        Self::CIntFromLaceInt,
        Self::CLaceIntFromCInt,
        Self::CSizeFromLaceInt,
        Self::CLaceIntFromCSize,
        Self::POSIXSSizeFromLaceInt,
        Self::POSIXLaceIntFromSSize,
    ];

    pub(crate) const fn index(self) -> usize {
        match self {
            Self::CoreInt32FromByte => 0,
            Self::CoreByteFromInt32 => 1,
            Self::CoreInt32FromLaceInt => 2,
            Self::CIntFromLaceInt => 3,
            Self::CLaceIntFromCInt => 4,
            Self::CSizeFromLaceInt => 5,
            Self::CLaceIntFromCSize => 6,
            Self::POSIXSSizeFromLaceInt => 7,
            Self::POSIXLaceIntFromSSize => 8,
        }
    }

    /// Returns the compiler-selected module allowed to authenticate this operation.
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

    /// Returns the exact component role spelling.
    pub const fn role_name(self) -> &'static str {
        match self {
            Self::CoreInt32FromByte => "int32_from_byte",
            Self::CoreByteFromInt32 => "byte_from_int32",
            Self::CoreInt32FromLaceInt => "int32_from_lace_int",
            Self::CIntFromLaceInt => "c_int_from_lace_int",
            Self::CLaceIntFromCInt => "lace_int_from_c_int",
            Self::CSizeFromLaceInt => "c_size_from_lace_int",
            Self::CLaceIntFromCSize => "lace_int_from_c_size",
            Self::POSIXSSizeFromLaceInt => "posix_ssize_from_lace_int",
            Self::POSIXLaceIntFromSSize => "lace_int_from_posix_ssize",
        }
    }

    /// Returns the declaration name fixed by the operation family.
    pub const fn declaration_name(self) -> &'static str {
        match self {
            Self::CoreInt32FromByte => "int32",
            Self::CoreByteFromInt32 => "byte",
            Self::CoreInt32FromLaceInt => "checked_int32",
            Self::CIntFromLaceInt => "int",
            Self::CLaceIntFromCInt | Self::CLaceIntFromCSize => "lace_int",
            Self::CSizeFromLaceInt => "size",
            Self::POSIXSSizeFromLaceInt => "ssize",
            Self::POSIXLaceIntFromSSize => "lace_int",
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

    /// Finds a role only within the requested authenticated component.
    pub(crate) fn for_role(
        role: EnvironmentModuleRole,
        name: &str,
    ) -> Option<ScalarBoundaryOperation> {
        Self::ALL.into_iter().find(|operation| {
            operation.environment_module_role() == role && operation.role_name() == name
        })
    }

    /// Returns whether this operation has no failure alternative.
    pub const fn is_total(self) -> bool {
        matches!(self, Self::CoreInt32FromByte)
    }
}

/// Exact program-owned identity of one authenticated scalar-boundary operation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ScalarBoundaryOperationID {
    operation: ScalarBoundaryOperation,
    compiler_operation: CompilerOperationID,
}

impl ScalarBoundaryOperationID {
    pub(crate) fn new(operation: ScalarBoundaryOperation, declaration: DeclRef) -> Self {
        Self {
            operation,
            compiler_operation: CompilerOperationID::new(
                CompilerOperation::ScalarBoundary(operation),
                declaration,
            ),
        }
    }

    /// Returns the closed operation represented by this identity.
    pub const fn operation(self) -> ScalarBoundaryOperation {
        self.operation
    }

    /// Returns the exact authenticated declaration selected by ordinary lookup.
    pub const fn declaration(self) -> DeclRef {
        self.compiler_operation.declaration()
    }

    /// Returns the general bodyless-callable identity used by HIR and LIR.
    pub const fn compiler_operation(self) -> CompilerOperationID {
        self.compiler_operation
    }

    /// Returns whether this identity belongs to one semantic program revision.
    pub fn belongs_to_program(self, program: SemanticProgramID) -> bool {
        self.compiler_operation.belongs_to_program(program)
    }
}

/// Exact nominal outcome constructors required by every checked boundary.
///
/// These IDs are captured once while authenticating Core's declarations. HIR
/// and LIR transport them as identities; lowering never searches for
/// `Success`, `Failure`, `BelowMinimum`, or `AboveMaximum` by spelling.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ScalarBoundaryOutcomeEvidence {
    result_enum: EnumID,
    success_case: EnumCaseID,
    success_payload: EnumCasePayloadSlotID,
    failure_case: EnumCaseID,
    failure_payload: EnumCasePayloadSlotID,
    integer_conversion_error_enum: EnumID,
    below_minimum_case: EnumCaseID,
    above_maximum_case: EnumCaseID,
}

impl ScalarBoundaryOutcomeEvidence {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        result_enum: EnumID,
        success_case: EnumCaseID,
        success_payload: EnumCasePayloadSlotID,
        failure_case: EnumCaseID,
        failure_payload: EnumCasePayloadSlotID,
        integer_conversion_error_enum: EnumID,
        below_minimum_case: EnumCaseID,
        above_maximum_case: EnumCaseID,
    ) -> Self {
        Self {
            result_enum,
            success_case,
            success_payload,
            failure_case,
            failure_payload,
            integer_conversion_error_enum,
            below_minimum_case,
            above_maximum_case,
        }
    }

    /// Returns the authenticated generic `Core.Result` enum.
    pub const fn result_enum(self) -> EnumID {
        self.result_enum
    }

    /// Returns the exact `Success` case of [`Self::result_enum`].
    pub const fn success_case(self) -> EnumCaseID {
        self.success_case
    }

    /// Returns the destination-valued payload slot of [`Self::success_case`].
    pub const fn success_payload(self) -> EnumCasePayloadSlotID {
        self.success_payload
    }

    /// Returns the exact `Failure` case of [`Self::result_enum`].
    pub const fn failure_case(self) -> EnumCaseID {
        self.failure_case
    }

    /// Returns the error-valued payload slot of [`Self::failure_case`].
    pub const fn failure_payload(self) -> EnumCasePayloadSlotID {
        self.failure_payload
    }

    /// Returns the authenticated `Core.IntegerConversionError` enum.
    pub const fn integer_conversion_error_enum(self) -> EnumID {
        self.integer_conversion_error_enum
    }

    /// Returns the exact error case for values below the destination range.
    pub const fn below_minimum_case(self) -> EnumCaseID {
        self.below_minimum_case
    }

    /// Returns the exact error case for values above the destination range.
    pub const fn above_maximum_case(self) -> EnumCaseID {
        self.above_maximum_case
    }
}

/// Checked source and callable evidence for one authenticated boundary operation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedScalarBoundaryOperation {
    id: ScalarBoundaryOperationID,
    module: ModuleID,
    declaration_span: Span,
    name_span: Span,
    signature_span: Span,
    signature: CallableSignature,
    outcome: Option<ScalarBoundaryOutcomeEvidence>,
}

impl CheckedScalarBoundaryOperation {
    pub(crate) fn new(
        id: ScalarBoundaryOperationID,
        module: ModuleID,
        declaration_span: Span,
        name_span: Span,
        signature_span: Span,
        signature: CallableSignature,
        outcome: Option<ScalarBoundaryOutcomeEvidence>,
    ) -> Self {
        assert_eq!(
            outcome.is_none(),
            id.operation().is_total(),
            "only the total Byte observation omits Result outcome evidence",
        );
        Self {
            id,
            module,
            declaration_span,
            name_span,
            signature_span,
            signature,
            outcome,
        }
    }

    /// Returns the exact authenticated operation identity.
    pub const fn id(&self) -> ScalarBoundaryOperationID {
        self.id
    }

    /// Returns the compiler-selected environment module containing the claim.
    pub const fn module(&self) -> ModuleID {
        self.module
    }

    /// Returns the complete source extent of the bodyless declaration.
    pub const fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// Returns the exact source span of the operation name.
    pub const fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the source extent of the written callable signature.
    pub const fn signature_span(&self) -> Span {
        self.signature_span
    }

    /// Returns the source-authenticated ordinary callable signature.
    pub const fn signature(&self) -> &CallableSignature {
        &self.signature
    }

    /// Returns exact nominal constructors for a checked Result-producing boundary.
    pub const fn outcome(&self) -> Option<ScalarBoundaryOutcomeEvidence> {
        self.outcome
    }
}

/// Complete authenticated scalar-boundary inventory for one semantic program.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedScalarBoundaryRegistry {
    operations: [Option<CheckedScalarBoundaryOperation>; ScalarBoundaryOperation::ALL.len()],
}

impl CheckedScalarBoundaryRegistry {
    pub(crate) fn empty() -> Self {
        Self {
            operations: std::array::from_fn(|_| None),
        }
    }

    pub(crate) fn insert(&mut self, operation: CheckedScalarBoundaryOperation) {
        let slot = &mut self.operations[operation.id().operation().index()];
        assert!(
            slot.replace(operation).is_none(),
            "one authenticated scalar-boundary operation is published once",
        );
    }

    /// Returns checked evidence for one operation when its component was activated.
    pub fn operation(
        &self,
        operation: ScalarBoundaryOperation,
    ) -> Option<&CheckedScalarBoundaryOperation> {
        self.operations[operation.index()].as_ref()
    }

    /// Iterates authenticated operations in closed compiler order.
    pub fn operations(&self) -> impl Iterator<Item = &CheckedScalarBoundaryOperation> {
        self.operations.iter().flatten()
    }

    /// Asserts complete-or-absent operation families for every component.
    ///
    /// Reduced compiler embeddings may omit this facility wholesale. Presence
    /// of any member is demand evidence and requires every sibling owned by
    /// the same environment role.
    pub(crate) fn assert_complete_families(&self) {
        for role in [
            EnvironmentModuleRole::Core,
            EnvironmentModuleRole::C,
            EnvironmentModuleRole::POSIX,
        ] {
            let family = ScalarBoundaryOperation::ALL
                .into_iter()
                .filter(|operation| operation.environment_module_role() == role)
                .collect::<Vec<_>>();
            let present = family
                .iter()
                .filter(|operation| self.operation(**operation).is_some())
                .count();
            assert!(
                present == 0 || present == family.len(),
                "a demanded scalar-boundary family must publish atomically",
            );
        }
    }
}
