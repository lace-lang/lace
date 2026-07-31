//! Authentication and semantic identity for target-owned type facilities.
//!
//! A `target(role)` declaration is intentionally only parsed evidence. Its
//! spelling and shape cannot grant compiler privilege: an ordinary source file
//! can reproduce both. This module authenticates the closed carrier,
//! pointer-constructor, and operation vocabulary by combining each claim with
//! the typed environment role supplied by the compiler driver, that role's
//! preallocated [`ModuleID`], and the already resolved [`TargetDescription`].
//! Structural validation returns a complete component inventory before any
//! target declaration is bound. Semantic checking then provisionally binds the
//! authenticated types needed to resolve operation signatures; failure can
//! leave those bindings only in a checker that is discarded. A
//! [`crate::CheckedProgram`] is published only after operation authentication
//! closes every activated facility family.
//!
//! [`TargetCarrier`], [`TargetPointerConstructorID`], and [`TargetOperation`]
//! record semantic identity, not physical representation. Width, alignment,
//! signedness, and pointer facts remain exclusively in [`TargetDescription`];
//! later target-aware lowering must query the checked program's retained
//! description rather than infer layout from these names.

use std::collections::HashMap;

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{
    DeclarationSyntax, TargetFacilityDeclarationKindSyntax, TargetFacilityDeclarationSyntax,
    TargetFacilityFunctionDeclarationSyntax, TargetFacilityTypeDeclarationSyntax,
};
use lace_target::{ABIIntegerLayout, IntegerSignedness, TargetDescription};

use crate::kernel::KernelPrimitiveTypeDeclarations;
use crate::modules::{EnvironmentModuleRole, EnvironmentModuleSyntaxInput, SemanticModuleLayout};
use crate::{
    CallableSignature, CheckedTypeTerm, CompilerOperation, CompilerOperationID, DeclRef,
    KernelPrimitiveTypeRole, ModuleID, ScalarBoundaryOperation, ScalarBoundaryOperationID,
    TypeStore,
};

/// Closed identity of one non-first-class foreign byte-region capability.
///
/// These identities classify compiler-authenticated call operands. They are
/// not C object carriers: no Lace value can store, copy, return, or otherwise
/// observe a region independently of the consuming foreign call.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ForeignByteRegionKind {
    /// A call-scoped read-only view of a selected by-value source copy.
    ReadOnly,
    /// An exclusive, mutable view whose complete source Array is written back.
    Mutable,
}

impl ForeignByteRegionKind {
    /// All region kinds in deterministic registry order.
    pub const ALL: [Self; 2] = [Self::ReadOnly, Self::Mutable];

    const fn index(self) -> usize {
        match self {
            Self::ReadOnly => 0,
            Self::Mutable => 1,
        }
    }

    /// Returns the exact authenticated target-role spelling.
    pub const fn role_name(self) -> &'static str {
        match self {
            Self::ReadOnly => "c_read_only_byte_region",
            Self::Mutable => "c_mutable_byte_region",
        }
    }

    /// Returns the exact declaration name in `C`.
    pub const fn declaration_name(self) -> &'static str {
        match self {
            Self::ReadOnly => "ReadOnlyByteRegion",
            Self::Mutable => "MutableByteRegion",
        }
    }

    /// Returns whether the region reloads and republishes its source Array.
    pub const fn is_mutable(self) -> bool {
        matches!(self, Self::Mutable)
    }

    /// Returns the canonical qualified diagnostic spelling.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::ReadOnly => "C.ReadOnlyByteRegion",
            Self::Mutable => "C.MutableByteRegion",
        }
    }

    fn for_role_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|kind| kind.role_name() == name)
    }
}

/// Storage identity accepted by one authenticated byte-region operation.
///
/// This identity controls overload selection after semantic checking has
/// prepared the source expression exactly once. It is deliberately narrower
/// than representation resemblance: only the compiler-owned Core declaration
/// can select either case.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ForeignByteRegionSourceKind {
    /// One fixed `Core.Array<N, Core.Byte>` value.
    ByteArray,
    /// One length-bearing `Core.String` value.
    String,
}

/// Closed identity of an authenticated source-to-byte-region operation.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ForeignByteRegionOperation {
    /// Forms a read-only region from one by-value fixed Byte Array.
    ReadOnlyArray,
    /// Forms a read-only region from one by-value length-bearing String.
    ReadOnlyString,
    /// Forms a mutable region from one exclusively borrowed fixed Byte Array.
    MutableArray,
}

impl ForeignByteRegionOperation {
    /// All region operations in deterministic registry order.
    pub const ALL: [Self; 3] = [
        Self::ReadOnlyArray,
        Self::ReadOnlyString,
        Self::MutableArray,
    ];

    const fn index(self) -> usize {
        match self {
            Self::ReadOnlyArray => 0,
            Self::ReadOnlyString => 1,
            Self::MutableArray => 2,
        }
    }

    /// Returns the exact authenticated target-role spelling.
    pub const fn role_name(self) -> &'static str {
        match self {
            Self::ReadOnlyArray => "c_read_only_array_byte_region",
            Self::ReadOnlyString => "c_read_only_string_byte_region",
            Self::MutableArray => "c_mutable_array_byte_region",
        }
    }

    /// Returns the declaration name shared by future source overloads.
    pub const fn declaration_name(self) -> &'static str {
        match self {
            Self::ReadOnlyArray | Self::ReadOnlyString => "read_only_byte_region",
            Self::MutableArray => "mutable_byte_region",
        }
    }

    /// Returns the exact authenticated Core source family.
    pub const fn source_kind(self) -> ForeignByteRegionSourceKind {
        match self {
            Self::ReadOnlyArray | Self::MutableArray => ForeignByteRegionSourceKind::ByteArray,
            Self::ReadOnlyString => ForeignByteRegionSourceKind::String,
        }
    }

    /// Returns the capability produced by this operation.
    pub const fn result_kind(self) -> ForeignByteRegionKind {
        match self {
            Self::ReadOnlyArray | Self::ReadOnlyString => ForeignByteRegionKind::ReadOnly,
            Self::MutableArray => ForeignByteRegionKind::Mutable,
        }
    }

    fn for_role_name(name: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|operation| operation.role_name() == name)
    }
}

/// Program-owned identity of one authenticated byte-region type declaration.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ForeignByteRegionTypeID {
    kind: ForeignByteRegionKind,
    declaration: DeclRef,
}

impl ForeignByteRegionTypeID {
    fn new(kind: ForeignByteRegionKind, declaration: DeclRef) -> Self {
        Self { kind, declaration }
    }

    /// Returns the capability kind denoted by this declaration.
    pub const fn kind(self) -> ForeignByteRegionKind {
        self.kind
    }

    /// Returns the exact authenticated declaration.
    pub const fn declaration(self) -> DeclRef {
        self.declaration
    }
}

/// Program-owned identity of one authenticated byte-region constructor.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ForeignByteRegionOperationID {
    operation: ForeignByteRegionOperation,
    declaration: DeclRef,
}

impl ForeignByteRegionOperationID {
    fn new(operation: ForeignByteRegionOperation, declaration: DeclRef) -> Self {
        Self {
            operation,
            declaration,
        }
    }

    /// Returns the closed operation selected by this declaration.
    pub const fn operation(self) -> ForeignByteRegionOperation {
        self.operation
    }

    /// Returns the exact authenticated declaration.
    pub const fn declaration(self) -> DeclRef {
        self.declaration
    }
}

/// Closed identity of one compiler-understood operation supplied by a target module.
///
/// Target operations are ordinary safe callables at use sites, but they are
/// neither kernel intrinsics nor foreign symbols. Keeping that distinction in
/// semantic identity lets lowering recognize operations without consulting a
/// declaration name or accidentally imposing a C-library dependency.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum TargetOperation {
    /// Equality over two target C `int` values.
    CEqual,
}

impl TargetOperation {
    /// Target-facility operations in deterministic registry order.
    pub const ALL: [Self; 1] = [Self::CEqual];

    const fn index(self) -> usize {
        match self {
            Self::CEqual => 0,
        }
    }

    /// Returns the owning compiler environment module.
    pub const fn environment_module_role(self) -> EnvironmentModuleRole {
        match self {
            Self::CEqual => EnvironmentModuleRole::C,
        }
    }

    /// Returns the exact `target(...)` role spelling.
    pub const fn role_name(self) -> &'static str {
        match self {
            Self::CEqual => "c_equal",
        }
    }

    /// Returns the declaration name required by the operation contract.
    pub const fn declaration_name(self) -> &'static str {
        match self {
            Self::CEqual => "equal",
        }
    }

    /// Returns the source-facing qualified name used in diagnostics.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::CEqual => "C.equal",
        }
    }

    fn for_role_name(name: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|operation| operation.role_name() == name)
    }
}

/// Target-owned integer type and ABI layout admitted for direct literal materialization.
///
/// The carrier identity comes from the checked target-facility registry. The
/// layout is queried from the program's retained [`TargetDescription`] when
/// this short-lived contract is requested; it is not copied into a type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TargetIntegerLiteralContract {
    carrier: TargetCarrier,
    layout: ABIIntegerLayout,
}

impl TargetIntegerLiteralContract {
    /// Returns the authenticated carrier that receives the literal value.
    pub fn carrier(self) -> TargetCarrier {
        self.carrier
    }

    /// Returns the target-owned ABI layout governing representable magnitudes.
    pub fn layout(self) -> ABIIntegerLayout {
        self.layout
    }

    /// Returns the greatest non-negative magnitude representable by this layout.
    ///
    /// `None` is a deliberate compiler-capability result for a future ABI
    /// integer wider than the prototype's positive `i128` literal carrier.
    pub fn maximum_non_negative_magnitude(self) -> Option<i128> {
        let width = self.layout.bit_width();
        match self.layout.signedness() {
            IntegerSignedness::Signed if width == 0 => None,
            IntegerSignedness::Signed if width <= 128 => Some(if width == 128 {
                i128::MAX
            } else {
                (1_i128 << (width - 1)) - 1
            }),
            IntegerSignedness::Unsigned if width < 128 => Some((1_i128 << width) - 1),
            IntegerSignedness::Signed | IntegerSignedness::Unsigned => None,
        }
    }
}

/// Exact program-owned identity of the authenticated `C.Ptr` constructor.
///
/// The wrapped declaration reference is intentionally private: matching source
/// spelling cannot manufacture this identity. Target authentication creates it
/// only after the complete C component has passed validation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TargetPointerConstructorID(DeclRef);

impl TargetPointerConstructorID {
    fn new(declaration: DeclRef) -> Self {
        Self(declaration)
    }

    /// Returns the exact authenticated declaration behind this constructor.
    pub fn declaration(self) -> DeclRef {
        self.0
    }

    pub(crate) fn belongs_to_program(self, program: crate::SemanticProgramID) -> bool {
        self.0.belongs_to_program(program)
    }

    /// Returns the canonical diagnostic spelling owned by this target role.
    pub const fn qualified_name(self) -> &'static str {
        "C.Ptr"
    }
}

/// Canonical identity of one authenticated target-owned carrier type.
///
/// This exhaustive set deliberately excludes the separately authenticated
/// `C.Ptr<T>` constructor and target operations. Keeping distinct semantic
/// kinds prevents a type constructor or operation from impersonating a
/// concrete target carrier merely because all use `target(role)` syntax.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum TargetCarrier {
    /// The target's C `int` carrier, exposed as `C.Int`.
    CInt,
    /// The target's C `size_t` carrier, exposed as `C.Size`.
    CSize,
    /// The target's opaque C `void *` carrier, exposed as `C.RawPtr`.
    CRawPointer,
    /// The target's POSIX `ssize_t` carrier, exposed as `POSIX.SSize`.
    POSIXSSize,
}

impl TargetCarrier {
    /// All carrier identities in deterministic registry and diagnostic order.
    pub const ALL: [Self; 4] = [Self::CInt, Self::CSize, Self::CRawPointer, Self::POSIXSSize];

    pub(crate) const fn index(self) -> usize {
        match self {
            Self::CInt => 0,
            Self::CSize => 1,
            Self::CRawPointer => 2,
            Self::POSIXSSize => 3,
        }
    }

    /// Returns the compiler-owned environment role that may declare this type.
    pub const fn environment_module_role(self) -> EnvironmentModuleRole {
        match self {
            Self::CInt | Self::CSize | Self::CRawPointer => EnvironmentModuleRole::C,
            Self::POSIXSSize => EnvironmentModuleRole::POSIX,
        }
    }

    /// Returns the exact role spelling admitted by target-facility syntax.
    pub const fn role_name(self) -> &'static str {
        match self {
            Self::CInt => "c_int",
            Self::CSize => "c_size",
            Self::CRawPointer => "c_raw_pointer",
            Self::POSIXSSize => "posix_ssize",
        }
    }

    /// Returns the exact declaration name fixed by this carrier contract.
    pub const fn declaration_name(self) -> &'static str {
        match self {
            Self::CInt => "Int",
            Self::CSize => "Size",
            Self::CRawPointer => "RawPtr",
            Self::POSIXSSize => "SSize",
        }
    }

    /// Returns the unambiguous source-level spelling used in diagnostics.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::CInt => "C.Int",
            Self::CSize => "C.Size",
            Self::CRawPointer => "C.RawPtr",
            Self::POSIXSSize => "POSIX.SSize",
        }
    }

    fn for_role_name(name: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|carrier| carrier.role_name() == name)
    }
}

/// Checked declaration, type, and module evidence for one carrier.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckedTargetCarrier {
    carrier: TargetCarrier,
    declaration: DeclRef,
    checked_type: CheckedTypeTerm,
    module: ModuleID,
}

/// Checked declaration and canonical type for one byte-region capability.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckedForeignByteRegionType {
    id: ForeignByteRegionTypeID,
    checked_type: CheckedTypeTerm,
    module: ModuleID,
}

impl CheckedForeignByteRegionType {
    pub(crate) fn new(
        id: ForeignByteRegionTypeID,
        checked_type: CheckedTypeTerm,
        module: ModuleID,
    ) -> Self {
        Self {
            id,
            checked_type,
            module,
        }
    }

    /// Returns the authenticated declaration identity.
    pub const fn id(self) -> ForeignByteRegionTypeID {
        self.id
    }

    /// Returns the canonical semantic capability type.
    pub const fn checked_type(self) -> CheckedTypeTerm {
        self.checked_type
    }

    /// Returns the owning C environment module.
    pub const fn module(self) -> ModuleID {
        self.module
    }
}

/// Checked source identity for one non-first-class region operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckedForeignByteRegionOperation {
    id: ForeignByteRegionOperationID,
    module: ModuleID,
    declaration_span: Span,
    name_span: Span,
}

impl CheckedForeignByteRegionOperation {
    pub(crate) fn new(
        id: ForeignByteRegionOperationID,
        module: ModuleID,
        declaration_span: Span,
        name_span: Span,
    ) -> Self {
        Self {
            id,
            module,
            declaration_span,
            name_span,
        }
    }

    /// Returns the authenticated operation identity.
    pub const fn id(self) -> ForeignByteRegionOperationID {
        self.id
    }

    /// Returns the owning C environment module.
    pub const fn module(self) -> ModuleID {
        self.module
    }

    /// Returns the complete declaration source extent.
    pub const fn declaration_span(self) -> Span {
        self.declaration_span
    }

    /// Returns the declared operation-name extent.
    pub const fn name_span(self) -> Span {
        self.name_span
    }
}

impl CheckedTargetCarrier {
    pub(crate) fn new(
        carrier: TargetCarrier,
        declaration: DeclRef,
        checked_type: CheckedTypeTerm,
        module: ModuleID,
    ) -> Self {
        Self {
            carrier,
            declaration,
            checked_type,
            module,
        }
    }

    /// Returns the canonical carrier identity.
    pub fn carrier(self) -> TargetCarrier {
        self.carrier
    }

    /// Returns the authenticated declaration reference published to lookup.
    pub fn declaration(self) -> DeclRef {
        self.declaration
    }

    /// Returns the canonical checked type denoted by the declaration.
    pub fn checked_type(self) -> CheckedTypeTerm {
        self.checked_type
    }

    /// Returns the exact activated environment module that owns the declaration.
    pub fn module(self) -> ModuleID {
        self.module
    }
}

/// Checked declaration and binder evidence for the target-owned `C.Ptr` constructor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedTargetPointerConstructor {
    id: TargetPointerConstructorID,
    module: ModuleID,
    name_span: Span,
    parameter_name: String,
    parameter_span: Span,
    annotation_span: Option<Span>,
    parameter_type: CheckedTypeTerm,
}

/// Checked source and callable evidence for one authenticated target operation.
///
/// The operation identity controls compiler behavior. The retained signature
/// is nevertheless source-derived canonical evidence so HIR, diagnostics, and
/// ordinary call selection all observe the declaration the user actually saw.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedTargetOperation {
    id: CompilerOperationID,
    module: ModuleID,
    declaration_span: Span,
    name_span: Span,
    signature_span: Span,
    signature: CallableSignature,
}

impl CheckedTargetOperation {
    pub(crate) fn new(
        id: CompilerOperationID,
        module: ModuleID,
        declaration_span: Span,
        name_span: Span,
        signature_span: Span,
        signature: CallableSignature,
    ) -> Self {
        Self {
            id,
            module,
            declaration_span,
            name_span,
            signature_span,
            signature,
        }
    }

    /// Returns the exact operation identity minted during authentication.
    pub fn id(&self) -> CompilerOperationID {
        self.id
    }

    /// Returns the exact declaration reference published to ordinary lookup.
    pub fn declaration(&self) -> DeclRef {
        self.id.declaration()
    }

    /// Returns the compiler-owned environment module containing this operation.
    pub fn module(&self) -> ModuleID {
        self.module
    }

    /// Returns the complete source extent of the operation declaration.
    pub fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// Returns the exact source span of the declared operation name.
    pub fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the source extent of the written callable signature.
    pub fn signature_span(&self) -> Span {
        self.signature_span
    }

    /// Returns the authenticated canonical callable signature.
    pub fn signature(&self) -> &CallableSignature {
        &self.signature
    }
}

impl CheckedTargetPointerConstructor {
    pub(crate) fn new(
        id: TargetPointerConstructorID,
        module: ModuleID,
        name_span: Span,
        parameter_name: String,
        parameter_span: Span,
        annotation_span: Option<Span>,
        parameter_type: CheckedTypeTerm,
    ) -> Self {
        Self {
            id,
            module,
            name_span,
            parameter_name,
            parameter_span,
            annotation_span,
            parameter_type,
        }
    }

    /// Returns the authenticated program-owned constructor identity.
    pub fn id(&self) -> TargetPointerConstructorID {
        self.id
    }

    /// Returns the exact target-facility declaration.
    pub fn declaration(&self) -> DeclRef {
        self.id.declaration()
    }

    /// Returns the exact activated C module that owns the declaration.
    pub fn module(&self) -> ModuleID {
        self.module
    }

    /// Returns the source span of the required `Ptr` declaration name.
    pub fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the source spelling of the alpha-insensitive type binder.
    pub fn parameter_name(&self) -> &str {
        &self.parameter_name
    }

    /// Returns the source span of the constructor's sole binder.
    pub fn parameter_span(&self) -> Span {
        self.parameter_span
    }

    /// Returns the written classifier annotation span, before omitted-`Type` sugar.
    pub fn annotation_span(&self) -> Option<Span> {
        self.annotation_span
    }

    /// Returns the effective classifier of the constructor's sole binder.
    pub fn parameter_type(&self) -> CheckedTypeTerm {
        self.parameter_type
    }
}

/// Complete authenticated target-facility knowledge for one checked program.
///
/// Absence is component-wide: a program that never activated C has no C
/// entries, while an activated C component contributes all three carriers,
/// its pointer constructor, and its operation inventory or semantic checking
/// fails. The same invariant applies independently to POSIX's carrier.
/// Closed extension families, currently scalar conversions and byte regions,
/// may be absent from a synthetic or earlier component, but cannot be partial.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedTargetFacilityRegistry {
    carriers: [Option<CheckedTargetCarrier>; 4],
    pointer_constructor: Option<CheckedTargetPointerConstructor>,
    operations: [Option<CheckedTargetOperation>; 1],
    byte_region_types: [Option<CheckedForeignByteRegionType>; 2],
    byte_region_operations: [Option<CheckedForeignByteRegionOperation>; 3],
}

impl CheckedTargetFacilityRegistry {
    pub(crate) fn empty() -> Self {
        Self {
            carriers: [None; 4],
            pointer_constructor: None,
            operations: [None],
            byte_region_types: [None; 2],
            byte_region_operations: [None; 3],
        }
    }

    pub(crate) fn insert(&mut self, entry: CheckedTargetCarrier) {
        let slot = &mut self.carriers[entry.carrier().index()];
        assert!(
            slot.is_none(),
            "one authenticated carrier is published once"
        );
        *slot = Some(entry);
    }

    pub(crate) fn insert_pointer_constructor(
        &mut self,
        constructor: CheckedTargetPointerConstructor,
    ) {
        assert!(
            self.pointer_constructor.replace(constructor).is_none(),
            "one authenticated C pointer constructor is published once",
        );
    }

    pub(crate) fn insert_operation(&mut self, operation: CheckedTargetOperation) {
        let CompilerOperation::Target(target) = operation.id().operation() else {
            panic!("the target-facility registry stores only target-authenticated operations")
        };
        let index = target.index();
        let slot = &mut self.operations[index];
        assert!(
            slot.replace(operation).is_none(),
            "one authenticated target operation is published once",
        );
    }

    pub(crate) fn insert_byte_region_type(&mut self, entry: CheckedForeignByteRegionType) {
        let slot = &mut self.byte_region_types[entry.id().kind().index()];
        assert!(
            slot.replace(entry).is_none(),
            "one authenticated byte-region type is published once",
        );
    }

    pub(crate) fn insert_byte_region_operation(
        &mut self,
        entry: CheckedForeignByteRegionOperation,
    ) {
        let slot = &mut self.byte_region_operations[entry.id().operation().index()];
        assert!(
            slot.replace(entry).is_none(),
            "one authenticated byte-region operation is published once",
        );
    }

    /// Asserts the complete-or-absent invariant before program publication.
    pub(crate) fn assert_complete_for_activated_roles(
        &self,
        activated_roles: impl IntoIterator<Item = EnvironmentModuleRole>,
        target_description: TargetDescription,
    ) {
        let activated_roles = activated_roles.into_iter().collect::<Vec<_>>();
        for carrier in TargetCarrier::ALL {
            let role_is_activated = activated_roles.contains(&carrier.environment_module_role());
            assert_eq!(
                self.carrier(carrier).is_some(),
                role_is_activated,
                "carrier registry presence must exactly follow complete activated components",
            );
        }
        assert_eq!(
            self.pointer_constructor.is_some(),
            activated_roles.contains(&EnvironmentModuleRole::C),
            "the pointer-constructor registry must exactly follow the complete C component",
        );
        for operation in TargetOperation::ALL {
            assert_eq!(
                self.operation(operation).is_some(),
                activated_roles.contains(&operation.environment_module_role()),
                "operation registry presence must exactly follow complete activated components",
            );
        }
        let byte_regions_are_available = activated_roles.contains(&EnvironmentModuleRole::C)
            && target_description
                .c_abi()
                .and_then(lace_target::CABI::byte_regions)
                .is_some();
        let region_types_are_complete = ForeignByteRegionKind::ALL
            .into_iter()
            .all(|kind| self.byte_region_type(kind).is_some());
        let region_types_are_absent = ForeignByteRegionKind::ALL
            .into_iter()
            .all(|kind| self.byte_region_type(kind).is_none());
        let region_operations_are_complete = ForeignByteRegionOperation::ALL
            .into_iter()
            .all(|operation| self.byte_region_operation(operation).is_some());
        let region_operations_are_absent = ForeignByteRegionOperation::ALL
            .into_iter()
            .all(|operation| self.byte_region_operation(operation).is_none());
        assert!(
            region_types_are_complete || region_types_are_absent,
            "a checked byte-region type family is complete or absent",
        );
        assert!(
            region_operations_are_complete || region_operations_are_absent,
            "a checked byte-region operation family is complete or absent",
        );
        assert_eq!(
            region_types_are_complete, region_operations_are_complete,
            "byte-region capabilities and construction operations publish together",
        );
        assert!(
            !region_types_are_complete || byte_regions_are_available,
            "a published byte-region family requires the audited target capability",
        );
    }

    /// Iterates authenticated entries in deterministic carrier order.
    pub fn carriers(&self) -> impl Iterator<Item = &CheckedTargetCarrier> {
        self.carriers.iter().flatten()
    }

    /// Returns checked evidence for one carrier when its component was activated.
    pub fn carrier(&self, carrier: TargetCarrier) -> Option<&CheckedTargetCarrier> {
        self.carriers[carrier.index()].as_ref()
    }

    /// Returns the authenticated `C.Ptr` constructor when C is activated.
    pub fn pointer_constructor(&self) -> Option<&CheckedTargetPointerConstructor> {
        self.pointer_constructor.as_ref()
    }

    /// Returns checked evidence for one operation when its component was activated.
    pub fn operation(&self, operation: TargetOperation) -> Option<&CheckedTargetOperation> {
        self.operations[operation.index()].as_ref()
    }

    /// Iterates authenticated operations in deterministic compiler order.
    pub fn operations(&self) -> impl Iterator<Item = &CheckedTargetOperation> {
        self.operations.iter().flatten()
    }

    /// Returns one authenticated byte-region capability type.
    pub fn byte_region_type(
        &self,
        kind: ForeignByteRegionKind,
    ) -> Option<&CheckedForeignByteRegionType> {
        self.byte_region_types[kind.index()].as_ref()
    }

    /// Returns one authenticated byte-region construction operation.
    pub fn byte_region_operation(
        &self,
        operation: ForeignByteRegionOperation,
    ) -> Option<&CheckedForeignByteRegionOperation> {
        self.byte_region_operations[operation.index()].as_ref()
    }

    /// Resolves a contextual target integer only from exact canonical type identity.
    ///
    /// Aliases normalize to the same checked type before this lookup. A rigid
    /// generic or unrelated type cannot match by name, width, or data shape.
    pub(crate) fn integer_literal_contract(
        &self,
        expected_type: CheckedTypeTerm,
        target: TargetDescription,
    ) -> Option<TargetIntegerLiteralContract> {
        let carrier = [
            TargetCarrier::CInt,
            TargetCarrier::CSize,
            TargetCarrier::POSIXSSize,
        ]
        .into_iter()
        .find(|carrier| {
            self.carrier(*carrier)
                .is_some_and(|entry| entry.checked_type() == expected_type)
        })?;
        let layout = match carrier {
            TargetCarrier::CInt => target.c_abi()?.int(),
            TargetCarrier::CSize => target.c_abi()?.size(),
            TargetCarrier::POSIXSSize => target.posix_abi()?.ssize(),
            TargetCarrier::CRawPointer => {
                unreachable!("raw pointers are excluded from the integer carrier set")
            }
        };
        Some(TargetIntegerLiteralContract { carrier, layout })
    }
}

/// A claim that passed the complete, non-publishing authentication phase.
#[derive(Clone, Copy)]
pub(crate) struct ValidatedTargetCarrierClaim<'syntax> {
    carrier: TargetCarrier,
    module: ModuleID,
    code_block_index: usize,
    declaration: &'syntax TargetFacilityDeclarationSyntax,
    type_declaration: &'syntax TargetFacilityTypeDeclarationSyntax,
}

/// A structurally exact byte-region type claim awaiting semantic binding.
#[derive(Clone, Copy)]
pub(crate) struct ValidatedForeignByteRegionTypeClaim<'syntax> {
    kind: ForeignByteRegionKind,
    module: ModuleID,
    code_block_index: usize,
    declaration: &'syntax TargetFacilityDeclarationSyntax,
    type_declaration: &'syntax TargetFacilityTypeDeclarationSyntax,
}

impl<'syntax> ValidatedForeignByteRegionTypeClaim<'syntax> {
    pub(crate) const fn kind(self) -> ForeignByteRegionKind {
        self.kind
    }

    pub(crate) const fn module(self) -> ModuleID {
        self.module
    }

    pub(crate) const fn code_block_index(self) -> usize {
        self.code_block_index
    }

    pub(crate) const fn declaration(self) -> &'syntax TargetFacilityDeclarationSyntax {
        self.declaration
    }

    pub(crate) const fn type_declaration(self) -> &'syntax TargetFacilityTypeDeclarationSyntax {
        self.type_declaration
    }

    pub(crate) fn type_id(self, declaration: DeclRef) -> ForeignByteRegionTypeID {
        ForeignByteRegionTypeID::new(self.kind, declaration)
    }
}

/// A structurally plausible non-first-class region operation awaiting authentication.
///
/// This claim proves only the declaration shape that cannot depend on name
/// resolution: the compiler-owned role, binder/parameter arity, parameter
/// labels and modes, and the presence of every required annotation. The type
/// expressions remain untrusted until imports and the exact Core vocabulary
/// have been bound. Keeping that distinction in the type system prevents a
/// copied `Array` or `Byte` spelling from acquiring component authority.
#[derive(Clone, Copy)]
pub(crate) struct StructurallyValidatedForeignByteRegionOperationClaim<'syntax> {
    operation: ForeignByteRegionOperation,
    module: ModuleID,
    code_block_index: usize,
    declaration: &'syntax TargetFacilityDeclarationSyntax,
    function_declaration: &'syntax TargetFacilityFunctionDeclarationSyntax,
}

impl<'syntax> StructurallyValidatedForeignByteRegionOperationClaim<'syntax> {
    pub(crate) const fn operation(self) -> ForeignByteRegionOperation {
        self.operation
    }

    pub(crate) const fn module(self) -> ModuleID {
        self.module
    }

    pub(crate) const fn code_block_index(self) -> usize {
        self.code_block_index
    }

    pub(crate) const fn declaration(self) -> &'syntax TargetFacilityDeclarationSyntax {
        self.declaration
    }

    pub(crate) const fn function_declaration(
        self,
    ) -> &'syntax TargetFacilityFunctionDeclarationSyntax {
        self.function_declaration
    }

    /// Mints binding authority only after canonical signature authentication.
    pub(crate) const fn authenticate(
        self,
    ) -> AuthenticatedForeignByteRegionOperationClaim<'syntax> {
        AuthenticatedForeignByteRegionOperationClaim { validated: self }
    }
}

/// Complete provenance and canonical-signature authority for one region operation.
///
/// Construction is private to this module. Semantic checking receives only a
/// structurally validated claim and can obtain this wrapper after proving that
/// its source, bounds, and result annotations denote the exact compiler-owned
/// declarations. The declaration binder therefore cannot accidentally publish
/// a role based on CST spelling alone.
#[derive(Clone, Copy)]
pub(crate) struct AuthenticatedForeignByteRegionOperationClaim<'syntax> {
    validated: StructurallyValidatedForeignByteRegionOperationClaim<'syntax>,
}

impl<'syntax> AuthenticatedForeignByteRegionOperationClaim<'syntax> {
    pub(crate) const fn module(self) -> ModuleID {
        self.validated.module()
    }

    pub(crate) const fn code_block_index(self) -> usize {
        self.validated.code_block_index()
    }

    pub(crate) const fn declaration(self) -> &'syntax TargetFacilityDeclarationSyntax {
        self.validated.declaration()
    }

    pub(crate) const fn function_declaration(
        self,
    ) -> &'syntax TargetFacilityFunctionDeclarationSyntax {
        self.validated.function_declaration()
    }

    pub(crate) fn operation_id(self, declaration: DeclRef) -> ForeignByteRegionOperationID {
        ForeignByteRegionOperationID::new(self.validated.operation(), declaration)
    }
}

impl<'syntax> ValidatedTargetCarrierClaim<'syntax> {
    pub(crate) fn carrier(self) -> TargetCarrier {
        self.carrier
    }

    pub(crate) fn module(self) -> ModuleID {
        self.module
    }

    pub(crate) fn code_block_index(self) -> usize {
        self.code_block_index
    }

    pub(crate) fn declaration(self) -> &'syntax TargetFacilityDeclarationSyntax {
        self.declaration
    }

    pub(crate) fn type_declaration(self) -> &'syntax TargetFacilityTypeDeclarationSyntax {
        self.type_declaration
    }
}

/// A structurally valid `c_pointer` claim awaiting its exact `Type` proof.
#[derive(Clone, Copy)]
pub(crate) struct StructurallyValidatedTargetPointerConstructorClaim<'syntax> {
    module: ModuleID,
    code_block_index: usize,
    declaration: &'syntax TargetFacilityDeclarationSyntax,
    type_declaration: &'syntax TargetFacilityTypeDeclarationSyntax,
}

impl<'syntax> StructurallyValidatedTargetPointerConstructorClaim<'syntax> {
    pub(crate) fn module(self) -> ModuleID {
        self.module
    }

    pub(crate) fn code_block_index(self) -> usize {
        self.code_block_index
    }

    pub(crate) fn declaration(self) -> &'syntax TargetFacilityDeclarationSyntax {
        self.declaration
    }

    pub(crate) fn type_declaration(self) -> &'syntax TargetFacilityTypeDeclarationSyntax {
        self.type_declaration
    }

    pub(crate) fn parameter(self) -> &'syntax lace_syntax::GenericParameterSyntax {
        &self
            .type_declaration
            .generic_parameters()
            .expect("a validated pointer constructor retains its binder")
            .parameters()[0]
    }

    /// Proves the written or implicit classifier is the kernel-owned `Type`.
    ///
    /// `None` denotes the ordinary omitted-annotation sugar only when the
    /// source parameter actually omitted its annotation. A written annotation
    /// must supply the declaration selected by semantic lookup, and that exact
    /// identity must match the authenticated kernel role. This is the only
    /// conversion from structural pointer syntax to binding authority.
    pub(crate) fn authenticate_parameter_classifier(
        self,
        resolved_written_classifier: Option<DeclRef>,
        kernel_primitives: KernelPrimitiveTypeDeclarations,
    ) -> Option<AuthenticatedTargetPointerConstructorClaim<'syntax>> {
        let expected = kernel_primitives.declaration(KernelPrimitiveTypeRole::Type);
        let classifier_is_exact = match (self.parameter().annotation(), resolved_written_classifier)
        {
            (None, None) => true,
            (Some(_), Some(actual)) => actual == expected,
            (None, Some(_)) | (Some(_), None) => false,
        };
        classifier_is_exact
            .then_some(AuthenticatedTargetPointerConstructorClaim { validated: self })
    }
}

/// A complete pointer-constructor claim authorized for semantic binding.
///
/// The wrapper has no crate-visible constructor. It can only be obtained by
/// proving the structurally validated binder's effective classifier against
/// the authenticated kernel primitive registry.
#[derive(Clone, Copy)]
pub(crate) struct AuthenticatedTargetPointerConstructorClaim<'syntax> {
    validated: StructurallyValidatedTargetPointerConstructorClaim<'syntax>,
}

/// A structurally exact target-operation claim awaiting canonical type proof.
///
/// Structure fixes the privileged role, owner, name, arity, and external
/// labels. Written type expressions still pass through ordinary scoped type
/// resolution before this claim can acquire declaration-binding authority.
#[derive(Clone, Copy)]
pub(crate) struct StructurallyValidatedTargetOperationClaim<'syntax> {
    operation: TargetOperation,
    module: ModuleID,
    code_block_index: usize,
    declaration: &'syntax TargetFacilityDeclarationSyntax,
    function_declaration: &'syntax TargetFacilityFunctionDeclarationSyntax,
}

impl<'syntax> StructurallyValidatedTargetOperationClaim<'syntax> {
    pub(crate) fn operation(self) -> TargetOperation {
        self.operation
    }

    pub(crate) fn module(self) -> ModuleID {
        self.module
    }

    pub(crate) fn code_block_index(self) -> usize {
        self.code_block_index
    }

    pub(crate) fn declaration(self) -> &'syntax TargetFacilityDeclarationSyntax {
        self.declaration
    }

    pub(crate) fn function_declaration(self) -> &'syntax TargetFacilityFunctionDeclarationSyntax {
        self.function_declaration
    }

    /// Proves that ordinary type resolution produced the operation-owned signature.
    pub(crate) fn authenticate_signature(
        self,
        checked_signature: CallableSignature,
        facilities: &CheckedTargetFacilityRegistry,
        kernel_primitives: KernelPrimitiveTypeDeclarations,
        types: &TypeStore,
    ) -> Option<AuthenticatedTargetOperationClaim<'syntax>> {
        let TargetOperation::CEqual = self.operation;
        let expected_parameter_type = facilities
            .carrier(TargetCarrier::CInt)
            .expect("C.equal authentication follows provisional C.Int binding")
            .checked_type();
        let expected_return_type =
            kernel_primitives.checked_type(KernelPrimitiveTypeRole::Bool, types);
        assert!(
            kernel_primitives.shares_program_with_module(self.module)
                && expected_parameter_type
                    .type_id()
                    .shares_program_with(expected_return_type.type_id()),
            "operation, carrier, and kernel evidence must share one semantic program",
        );
        let has_exact_parameters = checked_signature.parameters().len() == 2
            && checked_signature.parameters()[0].external_label() == Some("left")
            && checked_signature.parameters()[1].external_label() == Some("right")
            && checked_signature
                .parameters()
                .iter()
                .all(|parameter| parameter.checked_type() == expected_parameter_type);
        (has_exact_parameters
            && checked_signature.effects() == crate::CallableEffects::SAFE
            && checked_signature.return_type() == expected_return_type)
            .then_some(AuthenticatedTargetOperationClaim {
                validated: self,
                checked_signature,
            })
    }
}

/// A complete target-operation claim authorized for semantic binding.
///
/// There is no crate-visible constructor: only exact structural and canonical
/// signature authentication can mint this capability.
#[derive(Clone)]
pub(crate) struct AuthenticatedTargetOperationClaim<'syntax> {
    validated: StructurallyValidatedTargetOperationClaim<'syntax>,
    checked_signature: CallableSignature,
}

/// One target-owned scalar claim awaiting canonical boundary-type proof.
#[derive(Clone, Copy)]
pub(crate) struct StructurallyValidatedTargetScalarBoundaryClaim<'syntax> {
    operation: ScalarBoundaryOperation,
    module: ModuleID,
    code_block_index: usize,
    declaration: &'syntax TargetFacilityDeclarationSyntax,
    function_declaration: &'syntax TargetFacilityFunctionDeclarationSyntax,
}

impl<'syntax> StructurallyValidatedTargetScalarBoundaryClaim<'syntax> {
    pub(crate) fn operation(self) -> ScalarBoundaryOperation {
        self.operation
    }

    pub(crate) fn module(self) -> ModuleID {
        self.module
    }

    pub(crate) fn code_block_index(self) -> usize {
        self.code_block_index
    }

    pub(crate) fn declaration(self) -> &'syntax TargetFacilityDeclarationSyntax {
        self.declaration
    }

    pub(crate) fn function_declaration(self) -> &'syntax TargetFacilityFunctionDeclarationSyntax {
        self.function_declaration
    }

    pub(crate) fn authenticate_signature(
        self,
        signature: CallableSignature,
    ) -> AuthenticatedTargetScalarBoundaryClaim<'syntax> {
        AuthenticatedTargetScalarBoundaryClaim {
            validated: self,
            signature,
        }
    }
}

/// A target scalar declaration authorized to enter the shared bodyless binder.
#[derive(Clone)]
pub(crate) struct AuthenticatedTargetScalarBoundaryClaim<'syntax> {
    validated: StructurallyValidatedTargetScalarBoundaryClaim<'syntax>,
    signature: CallableSignature,
}

impl<'syntax> AuthenticatedTargetScalarBoundaryClaim<'syntax> {
    pub(crate) fn operation(&self) -> ScalarBoundaryOperation {
        self.validated.operation()
    }

    pub(crate) fn module(&self) -> ModuleID {
        self.validated.module()
    }

    pub(crate) fn code_block_index(&self) -> usize {
        self.validated.code_block_index()
    }

    pub(crate) fn declaration(&self) -> &'syntax TargetFacilityDeclarationSyntax {
        self.validated.declaration()
    }

    pub(crate) fn function_declaration(&self) -> &'syntax TargetFacilityFunctionDeclarationSyntax {
        self.validated.function_declaration()
    }

    pub(crate) fn signature(&self) -> &CallableSignature {
        &self.signature
    }

    pub(crate) fn operation_id(&self, declaration: DeclRef) -> ScalarBoundaryOperationID {
        ScalarBoundaryOperationID::new(self.operation(), declaration)
    }
}

impl<'syntax> AuthenticatedTargetOperationClaim<'syntax> {
    pub(crate) fn operation(&self) -> TargetOperation {
        self.validated.operation()
    }

    pub(crate) fn module(&self) -> ModuleID {
        self.validated.module()
    }

    pub(crate) fn code_block_index(&self) -> usize {
        self.validated.code_block_index()
    }

    pub(crate) fn declaration(&self) -> &'syntax TargetFacilityDeclarationSyntax {
        self.validated.declaration()
    }

    pub(crate) fn function_declaration(&self) -> &'syntax TargetFacilityFunctionDeclarationSyntax {
        self.validated.function_declaration()
    }

    pub(crate) fn checked_signature(&self) -> &CallableSignature {
        &self.checked_signature
    }

    /// Returns whether every identity in this capability has one program owner.
    pub(crate) fn belongs_to_program(&self, program: crate::SemanticProgramID) -> bool {
        self.module().belongs_to(program)
            && self
                .checked_signature
                .parameters()
                .iter()
                .all(|parameter| parameter.checked_type().type_id().belongs_to(program))
            && self
                .checked_signature
                .return_type()
                .type_id()
                .belongs_to(program)
    }

    /// Seals a newly allocated declaration with its compiler operation identity.
    pub(crate) fn operation_id(&self, declaration: DeclRef) -> CompilerOperationID {
        CompilerOperationID::new(CompilerOperation::Target(self.operation()), declaration)
    }
}

impl<'syntax> AuthenticatedTargetPointerConstructorClaim<'syntax> {
    pub(crate) fn module(self) -> ModuleID {
        self.validated.module()
    }

    pub(crate) fn code_block_index(self) -> usize {
        self.validated.code_block_index()
    }

    pub(crate) fn declaration(self) -> &'syntax TargetFacilityDeclarationSyntax {
        self.validated.declaration()
    }

    pub(crate) fn type_declaration(self) -> &'syntax TargetFacilityTypeDeclarationSyntax {
        self.validated.type_declaration()
    }

    pub(crate) fn parameter(self) -> &'syntax lace_syntax::GenericParameterSyntax {
        self.validated.parameter()
    }

    /// Seals a declaration allocated by consuming complete authentication.
    pub(crate) fn constructor_id(self, declaration: DeclRef) -> TargetPointerConstructorID {
        TargetPointerConstructorID::new(declaration)
    }
}

/// One claim whose provenance and source structure passed the first gate.
#[derive(Clone, Copy)]
pub(crate) enum StructurallyValidatedTargetFacilityClaim<'syntax> {
    Carrier(ValidatedTargetCarrierClaim<'syntax>),
    PointerConstructor(StructurallyValidatedTargetPointerConstructorClaim<'syntax>),
    Operation(StructurallyValidatedTargetOperationClaim<'syntax>),
    ScalarBoundary(StructurallyValidatedTargetScalarBoundaryClaim<'syntax>),
    ByteRegionType(ValidatedForeignByteRegionTypeClaim<'syntax>),
    ByteRegionOperation(StructurallyValidatedForeignByteRegionOperationClaim<'syntax>),
}

/// One authenticated target-type claim admitted to provisional binding.
///
/// Operations are deliberately absent: their annotations need these types in
/// ordinary lookup before canonical signature authentication can close the
/// complete facility inventory.
#[derive(Clone, Copy)]
pub(crate) enum AuthenticatedTargetTypeClaim<'syntax> {
    Carrier(ValidatedTargetCarrierClaim<'syntax>),
    PointerConstructor(AuthenticatedTargetPointerConstructorClaim<'syntax>),
    ByteRegion(ValidatedForeignByteRegionTypeClaim<'syntax>),
}

/// Closed roles participating in the current component transaction.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum TargetFacilityRole {
    Carrier(TargetCarrier),
    CPointer,
    Operation(TargetOperation),
    ScalarBoundary(ScalarBoundaryOperation),
    ByteRegionType(ForeignByteRegionKind),
    ByteRegionOperation(ForeignByteRegionOperation),
}

impl TargetFacilityRole {
    /// Roles every activated component must provide in all language epochs.
    ///
    /// Optional extension families are intentionally absent and validate their
    /// own complete-or-absent contract below. This lets focused compiler tests
    /// and older component revisions omit a family without allowing a partial
    /// family to publish ambiguous authority.
    const REQUIRED: [Self; 6] = [
        Self::Carrier(TargetCarrier::CInt),
        Self::Carrier(TargetCarrier::CSize),
        Self::Carrier(TargetCarrier::CRawPointer),
        Self::CPointer,
        Self::Operation(TargetOperation::CEqual),
        Self::Carrier(TargetCarrier::POSIXSSize),
    ];

    fn from_role_name(name: &str) -> Option<Self> {
        if name == "c_pointer" {
            Some(Self::CPointer)
        } else {
            TargetCarrier::for_role_name(name)
                .map(Self::Carrier)
                .or_else(|| TargetOperation::for_role_name(name).map(Self::Operation))
                .or_else(|| {
                    [EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX]
                        .into_iter()
                        .find_map(|role| ScalarBoundaryOperation::for_role(role, name))
                        .map(Self::ScalarBoundary)
                })
                .or_else(|| ForeignByteRegionKind::for_role_name(name).map(Self::ByteRegionType))
                .or_else(|| {
                    ForeignByteRegionOperation::for_role_name(name).map(Self::ByteRegionOperation)
                })
        }
    }

    const fn environment_module_role(self) -> EnvironmentModuleRole {
        match self {
            Self::Carrier(carrier) => carrier.environment_module_role(),
            Self::CPointer => EnvironmentModuleRole::C,
            Self::Operation(operation) => operation.environment_module_role(),
            Self::ScalarBoundary(operation) => operation.environment_module_role(),
            Self::ByteRegionType(_) | Self::ByteRegionOperation(_) => EnvironmentModuleRole::C,
        }
    }

    const fn role_name(self) -> &'static str {
        match self {
            Self::Carrier(carrier) => carrier.role_name(),
            Self::CPointer => "c_pointer",
            Self::Operation(operation) => operation.role_name(),
            Self::ScalarBoundary(operation) => operation.role_name(),
            Self::ByteRegionType(kind) => kind.role_name(),
            Self::ByteRegionOperation(operation) => operation.role_name(),
        }
    }
}

/// Validates target-component provenance and source structure without binding.
///
/// The returned list exists only when every recognized claim has the exact
/// module, kind, name, and arity required by its compiler identity and every
/// activated component is structurally complete. The pointer claim still
/// requires the checker's exact semantic proof that its effective classifier
/// is the authenticated kernel `Type`; no declaration is bound between these
/// two atomic gates. Malformed recognized claims occupy their role for
/// completeness accounting so one mistake receives one useful diagnostic
/// instead of a secondary “missing role” cascade.
pub(crate) fn validate_target_facility_claims<'syntax>(
    environment_modules: &'syntax [EnvironmentModuleSyntaxInput<'syntax>],
    module_layout: &SemanticModuleLayout,
    target_description: TargetDescription,
) -> Result<Vec<StructurallyValidatedTargetFacilityClaim<'syntax>>, Vec<Diagnostic>> {
    let mut claims = Vec::new();
    let mut diagnostics = Vec::new();

    for environment in environment_modules {
        let role = environment.role();
        if !matches!(
            role,
            EnvironmentModuleRole::C | EnvironmentModuleRole::POSIX
        ) {
            continue;
        }

        let target_supports_role = match role {
            EnvironmentModuleRole::C => target_description.c_abi().is_some(),
            EnvironmentModuleRole::POSIX => target_description.posix_abi().is_some(),
            EnvironmentModuleRole::Core | EnvironmentModuleRole::UTF8 => true,
        };
        assert!(
            target_supports_role,
            "semantic input validation must reject target modules unsupported by the resolved target"
        );

        let module = module_layout
            .environment_id(role)
            .expect("every activated component has one preallocated module identity");
        let mut seen = HashMap::<TargetFacilityRole, Span>::new();

        for chunk in environment.module().chunks() {
            for declaration in chunk.module().declarations() {
                let DeclarationSyntax::TargetFacility(declaration) = declaration else {
                    continue;
                };
                let role_name = declaration.prefix().role().text();
                let Some(facility) = TargetFacilityRole::from_role_name(role_name) else {
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        format!("unknown target-facility role `{role_name}`"),
                        Label::new(
                            declaration.prefix().role().span(),
                            "this role is not part of the authenticated target-facility vocabulary",
                        ),
                    ));
                    continue;
                };

                let first_claim_span = seen.get(&facility).copied();
                seen.entry(facility).or_insert_with(|| declaration.span());

                if facility.environment_module_role() != role {
                    let subject = match facility {
                        TargetFacilityRole::Carrier(_) => "target-carrier",
                        TargetFacilityRole::CPointer => "target-pointer",
                        TargetFacilityRole::Operation(_) => "target-operation",
                        TargetFacilityRole::ScalarBoundary(_) => "scalar-boundary operation",
                        TargetFacilityRole::ByteRegionType(_) => "foreign byte-region type",
                        TargetFacilityRole::ByteRegionOperation(_) => {
                            "foreign byte-region operation"
                        }
                    };
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        format!(
                            "{subject} role `{}` belongs to the {} environment module",
                            facility.role_name(),
                            module_role_name(facility.environment_module_role()),
                        ),
                        Label::new(
                            declaration.span(),
                            format!(
                                "this claim appears in the {} environment module",
                                module_role_name(role),
                            ),
                        ),
                    ));
                    continue;
                }

                if let TargetFacilityRole::ScalarBoundary(operation) = facility {
                    let TargetFacilityDeclarationKindSyntax::Function(function_declaration) =
                        declaration.kind()
                    else {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            format!(
                                "scalar-boundary role `{}` requires a function declaration",
                                operation.role_name(),
                            ),
                            Label::new(
                                declaration.kind().span(),
                                "declare this role with one bodyless `func` signature",
                            ),
                        ));
                        continue;
                    };
                    let signature = function_declaration.signature();
                    if signature.name().text() != operation.declaration_name() {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            format!(
                                "scalar-boundary role `{}` must declare `{}`",
                                operation.role_name(),
                                operation.declaration_name(),
                            ),
                            Label::new(
                                signature.name().span(),
                                format!(
                                    "expected `{}` for this role",
                                    operation.declaration_name()
                                ),
                            ),
                        ));
                        continue;
                    }
                    let parameters = signature.parameters().parameters();
                    if parameters.len() != 1 {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            format!(
                                "scalar-boundary operation `{}` requires exactly one parameter",
                                operation.qualified_name(),
                            ),
                            Label::new(
                                signature.parameters().span(),
                                "declare one explicitly typed positional parameter",
                            ),
                        ));
                        continue;
                    }
                    let parameter = &parameters[0];
                    if parameter.external_label().is_some() || parameter.type_expression().is_none()
                    {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            format!(
                                "scalar-boundary operation `{}` requires one explicitly typed positional parameter",
                                operation.qualified_name(),
                            ),
                            Label::new(
                                parameter.span(),
                                "remove the external label and retain the type annotation",
                            ),
                        ));
                        continue;
                    }
                    if let Some(first_span) = first_claim_span {
                        diagnostics.push(
                            Diagnostic::new(
                                Severity::Error,
                                format!(
                                    "duplicate scalar-boundary role `{}`",
                                    operation.role_name()
                                ),
                                Label::new(declaration.span(), "this role was already claimed"),
                            )
                            .with_secondary_label(Label::new(
                                first_span,
                                "the first claim is here",
                            )),
                        );
                        continue;
                    }
                    claims.push(StructurallyValidatedTargetFacilityClaim::ScalarBoundary(
                        StructurallyValidatedTargetScalarBoundaryClaim {
                            operation,
                            module,
                            code_block_index: chunk.code_block_index(),
                            declaration,
                            function_declaration,
                        },
                    ));
                    continue;
                }

                if let TargetFacilityRole::ByteRegionType(kind) = facility {
                    let TargetFacilityDeclarationKindSyntax::Type(type_declaration) =
                        declaration.kind()
                    else {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            format!(
                                "foreign byte-region role `{}` requires a type declaration",
                                kind.role_name(),
                            ),
                            Label::new(
                                declaration.kind().span(),
                                format!(
                                    "declare this role with `type {};`",
                                    kind.declaration_name()
                                ),
                            ),
                        ));
                        continue;
                    };
                    if type_declaration.name().text() != kind.declaration_name()
                        || type_declaration.generic_parameters().is_some()
                    {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            format!(
                                "foreign byte-region role `{}` requires exact nongeneric type `{}`",
                                kind.role_name(),
                                kind.declaration_name(),
                            ),
                            Label::new(
                                type_declaration.span(),
                                "this capability declaration does not match its compiler contract",
                            ),
                        ));
                        continue;
                    }
                    if let Some(first_span) = first_claim_span {
                        diagnostics.push(
                            Diagnostic::new(
                                Severity::Error,
                                format!(
                                    "duplicate foreign byte-region role `{}`",
                                    kind.role_name()
                                ),
                                Label::new(declaration.span(), "this role was already claimed"),
                            )
                            .with_secondary_label(Label::new(
                                first_span,
                                "the first claim is here",
                            )),
                        );
                        continue;
                    }
                    claims.push(StructurallyValidatedTargetFacilityClaim::ByteRegionType(
                        ValidatedForeignByteRegionTypeClaim {
                            kind,
                            module,
                            code_block_index: chunk.code_block_index(),
                            declaration,
                            type_declaration,
                        },
                    ));
                    continue;
                }

                if let TargetFacilityRole::ByteRegionOperation(operation) = facility {
                    let TargetFacilityDeclarationKindSyntax::Function(function_declaration) =
                        declaration.kind()
                    else {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            format!(
                                "foreign byte-region role `{}` requires a function declaration",
                                operation.role_name(),
                            ),
                            Label::new(
                                declaration.kind().span(),
                                "declare the exact compiler-owned region-construction signature",
                            ),
                        ));
                        continue;
                    };
                    if !byte_region_operation_structure_is_exact(operation, function_declaration) {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            format!(
                                "foreign byte-region operation `{}` has the wrong signature",
                                operation.declaration_name(),
                            ),
                            Label::new(
                                function_declaration.span(),
                                "this declaration must use the compiler-defined source-specific byte-region signature",
                            ),
                        ));
                        continue;
                    }
                    if let Some(first_span) = first_claim_span {
                        diagnostics.push(
                            Diagnostic::new(
                                Severity::Error,
                                format!(
                                    "duplicate foreign byte-region role `{}`",
                                    operation.role_name()
                                ),
                                Label::new(declaration.span(), "this role was already claimed"),
                            )
                            .with_secondary_label(Label::new(
                                first_span,
                                "the first claim is here",
                            )),
                        );
                        continue;
                    }
                    claims.push(
                        StructurallyValidatedTargetFacilityClaim::ByteRegionOperation(
                            StructurallyValidatedForeignByteRegionOperationClaim {
                                operation,
                                module,
                                code_block_index: chunk.code_block_index(),
                                declaration,
                                function_declaration,
                            },
                        ),
                    );
                    continue;
                }

                if let TargetFacilityRole::Operation(operation) = facility {
                    let TargetFacilityDeclarationKindSyntax::Function(function_declaration) =
                        declaration.kind()
                    else {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            format!(
                                "target-operation role `{}` requires a function declaration",
                                operation.role_name(),
                            ),
                            Label::new(
                                declaration.kind().span(),
                                "declare this role with `func equal(left lhs: Int, right rhs: Int) -> Bool;`",
                            ),
                        ));
                        continue;
                    };
                    let signature = function_declaration.signature();
                    if signature.name().text() != operation.declaration_name() {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            format!(
                                "target-operation role `{}` must declare `{}`",
                                operation.role_name(),
                                operation.declaration_name(),
                            ),
                            Label::new(
                                signature.name().span(),
                                format!(
                                    "expected `{}` for this role",
                                    operation.declaration_name()
                                ),
                            ),
                        ));
                        continue;
                    }
                    let parameters = signature.parameters().parameters();
                    if parameters.len() != 2 {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            "target operation `C.equal` requires exactly two parameters",
                            Label::new(
                                signature.parameters().span(),
                                "declare `left lhs: Int` followed by `right rhs: Int`",
                            ),
                        ));
                        continue;
                    }
                    let expected_labels = ["left", "right"];
                    let mut labels_are_exact = true;
                    for (parameter, expected_label) in parameters.iter().zip(expected_labels) {
                        let actual_label = parameter.external_label().map(|label| label.text());
                        if actual_label != Some(expected_label) {
                            labels_are_exact = false;
                            let span = parameter
                                .external_label()
                                .map_or(parameter.internal_name().span(), |label| label.span());
                            diagnostics.push(Diagnostic::new(
                                Severity::Error,
                                format!(
                                    "target operation `C.equal` requires external label `{expected_label}`"
                                ),
                                Label::new(
                                    span,
                                    format!(
                                        "write `{expected_label} {}` using the two-name parameter form",
                                        parameter.internal_name().text(),
                                    ),
                                ),
                            ));
                            break;
                        }
                        if parameter.type_expression().is_none() {
                            labels_are_exact = false;
                            diagnostics.push(Diagnostic::new(
                                Severity::Error,
                                "target operation `C.equal` parameters require explicit types",
                                Label::new(
                                    parameter.span(),
                                    "write the exact `C.Int` carrier type as `Int` in this module",
                                ),
                            ));
                            break;
                        }
                    }
                    if !labels_are_exact {
                        continue;
                    }
                    if let Some(first_span) = first_claim_span {
                        diagnostics.push(
                            Diagnostic::new(
                                Severity::Error,
                                "duplicate target-operation role `c_equal`",
                                Label::new(declaration.span(), "this role was already claimed"),
                            )
                            .with_secondary_label(Label::new(
                                first_span,
                                "the first claim is here",
                            )),
                        );
                        continue;
                    }
                    claims.push(StructurallyValidatedTargetFacilityClaim::Operation(
                        StructurallyValidatedTargetOperationClaim {
                            operation,
                            module,
                            code_block_index: chunk.code_block_index(),
                            declaration,
                            function_declaration,
                        },
                    ));
                    continue;
                }

                if facility == TargetFacilityRole::CPointer {
                    let TargetFacilityDeclarationKindSyntax::Type(type_declaration) =
                        declaration.kind()
                    else {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            "target-pointer role `c_pointer` requires a type-constructor declaration",
                            Label::new(
                                declaration.kind().span(),
                                "declare this role with `type Ptr<T>;`",
                            ),
                        ));
                        continue;
                    };
                    if type_declaration.name().text() != "Ptr" {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            "target-pointer role `c_pointer` must declare `Ptr`",
                            Label::new(
                                type_declaration.name().span(),
                                "expected `Ptr` for this role",
                            ),
                        ));
                        continue;
                    }
                    let Some(parameters) = type_declaration.generic_parameters() else {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            "target-pointer constructor `C.Ptr` requires exactly one type parameter",
                            Label::new(
                                type_declaration.name().span(),
                                "add one generic parameter such as `<T>`",
                            ),
                        ));
                        continue;
                    };
                    if parameters.parameters().len() != 1 {
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            "target-pointer constructor `C.Ptr` requires exactly one type parameter",
                            Label::new(parameters.span(), "this binder must contain one parameter"),
                        ));
                        continue;
                    }
                    if let Some(first_span) = first_claim_span {
                        diagnostics.push(
                            Diagnostic::new(
                                Severity::Error,
                                "duplicate target-pointer role `c_pointer`",
                                Label::new(declaration.span(), "this role was already claimed"),
                            )
                            .with_secondary_label(Label::new(
                                first_span,
                                "the first claim is here",
                            )),
                        );
                        continue;
                    }
                    claims.push(
                        StructurallyValidatedTargetFacilityClaim::PointerConstructor(
                            StructurallyValidatedTargetPointerConstructorClaim {
                                module,
                                code_block_index: chunk.code_block_index(),
                                declaration,
                                type_declaration,
                            },
                        ),
                    );
                    continue;
                }

                let TargetFacilityRole::Carrier(carrier) = facility else {
                    unreachable!("the pointer constructor returned through its dedicated path")
                };

                let TargetFacilityDeclarationKindSyntax::Type(type_declaration) =
                    declaration.kind()
                else {
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        format!(
                            "target-carrier role `{}` requires a type declaration",
                            carrier.role_name(),
                        ),
                        Label::new(
                            declaration.kind().span(),
                            format!(
                                "declare this role with `type {};`",
                                carrier.declaration_name(),
                            ),
                        ),
                    ));
                    continue;
                };

                if type_declaration.name().text() != carrier.declaration_name() {
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        format!(
                            "target-carrier role `{}` must declare `{}`",
                            carrier.role_name(),
                            carrier.declaration_name(),
                        ),
                        Label::new(
                            type_declaration.name().span(),
                            format!("expected `{}` for this role", carrier.declaration_name()),
                        ),
                    ));
                    continue;
                }

                if let Some(parameters) = type_declaration.generic_parameters() {
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        format!(
                            "target-carrier role `{}` must be nongeneric",
                            carrier.role_name(),
                        ),
                        Label::new(parameters.span(), "remove this generic parameter clause"),
                    ));
                    continue;
                }

                if let Some(first_span) = first_claim_span {
                    diagnostics.push(
                        Diagnostic::new(
                            Severity::Error,
                            format!("duplicate target-carrier role `{}`", carrier.role_name()),
                            Label::new(declaration.span(), "this role was already claimed"),
                        )
                        .with_secondary_label(Label::new(first_span, "the first claim is here")),
                    );
                    continue;
                }

                claims.push(StructurallyValidatedTargetFacilityClaim::Carrier(
                    ValidatedTargetCarrierClaim {
                        carrier,
                        module,
                        code_block_index: chunk.code_block_index(),
                        declaration,
                        type_declaration,
                    },
                ));
            }
        }

        let component_span = environment
            .module()
            .chunks()
            .first()
            .map(|chunk| chunk.module().span());
        for required in TargetFacilityRole::REQUIRED
            .into_iter()
            .filter(|facility| facility.environment_module_role() == role)
        {
            if !seen.contains_key(&required) {
                let component_span = component_span.expect(
                    "semantic input validation requires source for an activated target component",
                );
                let (message, label) = match required {
                    TargetFacilityRole::Carrier(carrier) => (
                        format!(
                            "compiler {} component is missing target-carrier role `{}`",
                            module_role_name(role),
                            carrier.role_name(),
                        ),
                        format!(
                            "this component must declare `target({}) type {};`",
                            carrier.role_name(),
                            carrier.declaration_name(),
                        ),
                    ),
                    TargetFacilityRole::CPointer => (
                        "compiler C component is missing target-pointer role `c_pointer`"
                            .to_owned(),
                        "this component must declare `target(c_pointer) type Ptr<T>;`".to_owned(),
                    ),
                    TargetFacilityRole::Operation(operation) => (
                        format!(
                            "compiler C component is missing target-operation role `{}`",
                            operation.role_name(),
                        ),
                        "this component must declare `target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;`".to_owned(),
                    ),
                    TargetFacilityRole::ScalarBoundary(_) => {
                        unreachable!("scalar completeness is checked as its own optional family")
                    },
                    TargetFacilityRole::ByteRegionType(_)
                    | TargetFacilityRole::ByteRegionOperation(_) => {
                        unreachable!(
                            "byte-region completeness is checked as its own optional family"
                        )
                    }
                };
                diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    message,
                    Label::new(component_span, label),
                ));
            }
        }

        let scalar_family_is_demanded = seen
            .keys()
            .any(|facility| matches!(facility, TargetFacilityRole::ScalarBoundary(_)));
        if scalar_family_is_demanded {
            for operation in ScalarBoundaryOperation::ALL
                .into_iter()
                .filter(|operation| operation.environment_module_role() == role)
            {
                let required = TargetFacilityRole::ScalarBoundary(operation);
                if !seen.contains_key(&required) {
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        format!(
                            "compiler {} component is missing scalar-boundary role `{}`",
                            module_role_name(role),
                            operation.role_name(),
                        ),
                        Label::new(
                            component_span.expect(
                                "an activated target component retains a source diagnostic span",
                            ),
                            format!(
                                "declare the authenticated bodyless `{}` operation",
                                operation.qualified_name()
                            ),
                        ),
                    ));
                }
            }
        }

        let byte_region_family_is_demanded = role == EnvironmentModuleRole::C
            && seen.keys().any(|facility| {
                matches!(
                    facility,
                    TargetFacilityRole::ByteRegionType(_)
                        | TargetFacilityRole::ByteRegionOperation(_)
                )
            });
        if byte_region_family_is_demanded {
            let required_roles = ForeignByteRegionKind::ALL
                .into_iter()
                .map(TargetFacilityRole::ByteRegionType)
                .chain(
                    ForeignByteRegionOperation::ALL
                        .into_iter()
                        .map(TargetFacilityRole::ByteRegionOperation),
                );
            for required in required_roles {
                if seen.contains_key(&required) {
                    continue;
                }
                let (message, label) = match required {
                    TargetFacilityRole::ByteRegionType(kind) => (
                        format!(
                            "compiler C component is missing foreign byte-region role `{}`",
                            kind.role_name(),
                        ),
                        format!(
                            "this component must declare `target({}) type {};`",
                            kind.role_name(),
                            kind.declaration_name(),
                        ),
                    ),
                    TargetFacilityRole::ByteRegionOperation(operation) => (
                        format!(
                            "compiler C component is missing foreign byte-region operation `{}`",
                            operation.role_name(),
                        ),
                        format!(
                            "this component must declare the authenticated `{}` Array operation",
                            operation.declaration_name(),
                        ),
                    ),
                    TargetFacilityRole::Carrier(_)
                    | TargetFacilityRole::CPointer
                    | TargetFacilityRole::Operation(_)
                    | TargetFacilityRole::ScalarBoundary(_) => {
                        unreachable!("the byte-region family enumerates only byte-region roles")
                    }
                };
                diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    message,
                    Label::new(
                        component_span.expect(
                            "an activated target component retains a source diagnostic span",
                        ),
                        label,
                    ),
                ));
            }
        }
    }

    if diagnostics.is_empty() {
        Ok(claims)
    } else {
        Err(diagnostics)
    }
}

/// Recognizes the source structure shared by authenticated region operations.
///
/// Type-expression spellings are deliberately absent from this phase. Imports,
/// aliases, and same-named declarations have not been resolved yet, so a CST
/// comparison here could not prove that `Core.Array`, `Core.Byte`,
/// `Core.String`, or a region result denotes the compiler-owned declaration.
/// The later semantic gate consumes this claim and performs those exact
/// identity checks.
fn byte_region_operation_structure_is_exact(
    operation: ForeignByteRegionOperation,
    declaration: &TargetFacilityFunctionDeclarationSyntax,
) -> bool {
    let signature = declaration.signature();
    if signature.name().text() != operation.declaration_name() {
        return false;
    }
    match operation.source_kind() {
        ForeignByteRegionSourceKind::ByteArray => {
            let Some(generic_parameters) = signature.generic_parameters() else {
                return false;
            };
            let [count_parameter] = generic_parameters.parameters() else {
                return false;
            };
            if count_parameter.name().text() != "N" || count_parameter.annotation().is_none() {
                return false;
            }
        }
        ForeignByteRegionSourceKind::String => {
            if signature.generic_parameters().is_some() {
                return false;
            }
        }
    }

    let [source, start, count] = signature.parameters().parameters() else {
        return false;
    };
    let source_mode_is_exact = match operation {
        ForeignByteRegionOperation::ReadOnlyArray | ForeignByteRegionOperation::ReadOnlyString => {
            source.passing_mode().is_none()
        }
        ForeignByteRegionOperation::MutableArray => source
            .passing_mode()
            .is_some_and(|mode| mode.keyword().text() == "inout"),
    };
    let source_names_are_exact = match operation {
        ForeignByteRegionOperation::ReadOnlyArray | ForeignByteRegionOperation::ReadOnlyString => {
            source
                .external_label()
                .is_some_and(|label| label.text() == "from")
                && source.internal_name().text() == "source"
        }
        ForeignByteRegionOperation::MutableArray => {
            source
                .external_label()
                .is_some_and(|label| label.text() == "into")
                && source.internal_name().text() == "destination"
        }
    };
    source_mode_is_exact
        && source_names_are_exact
        && source.type_expression().is_some()
        && start
            .external_label()
            .is_some_and(|label| label.text() == "starting_at")
        && start.internal_name().text() == "start"
        && start.passing_mode().is_none()
        && start.type_expression().is_some()
        && count
            .external_label()
            .is_some_and(|label| label.text() == "count")
        && count.internal_name().text() == "selected_count"
        && count.passing_mode().is_none()
        && count.type_expression().is_some()
}

fn module_role_name(role: EnvironmentModuleRole) -> &'static str {
    match role {
        EnvironmentModuleRole::Core => "Core",
        EnvironmentModuleRole::UTF8 => "UTF8",
        EnvironmentModuleRole::C => "C",
        EnvironmentModuleRole::POSIX => "POSIX",
    }
}
