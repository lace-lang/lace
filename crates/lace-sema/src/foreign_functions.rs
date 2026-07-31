//! Checked foreign declarations and their target-specific ABI evidence.
//!
//! A foreign declaration participates in ordinary Lace name lookup and call
//! checking, but its implementation is identified by static linkage metadata
//! rather than a Lace body. This module keeps those two contracts separate:
//! [`CallableSignature`] is the logical language-level signature, while
//! [`ForeignABILoweringSignature`] records the target lowering of the logical
//! slots and [`ForeignABICompatibilitySignature`] deliberately removes source
//! ordinals for later link-unit compatibility checks.
//!
//! Construction is crate-private because a parsed `foreign(...)` spelling is
//! not evidence by itself. Semantic checking first validates an entire batch
//! without identities, then binds all declarations and publishes this store in
//! one transaction.  Consumers can consequently treat every entry as fully
//! decoded, target-supported, and ABI-admissible.

use std::fmt::{self, Write as _};

use lace_source::Span;
use lace_target::{
    ABIIntegerLayout, ABIPointerLayout, ForeignCallingConvention, TargetDescription,
};

use crate::declarations::DeclarationSyntaxDomain;
use crate::{
    CallableEffects, CallableSignature, CheckedTypeTerm, DeclRef, ForeignObjectRepresentation,
    ForeignObjectTypeClassification, ModuleID, ScopeID, SemanticProgramID, TargetCarrier,
    TypeStore,
};

/// Stable identity of one checked foreign function in a semantic program.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ForeignFunctionID {
    program: SemanticProgramID,
    index: usize,
}

impl ForeignFunctionID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    /// Returns whether this identity belongs to `program`.
    pub fn belongs_to_program(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the store ordinal, primarily for diagnostics and debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Exact decoded bytes of one external symbol name.
///
/// The initial source literal decoder always produces UTF-8, but linkage
/// identity is byte-oriented.  Exposing bytes prevents later native lookup
/// from accidentally applying identifier rules, Unicode normalization, or
/// source-spelling equality to a platform symbol.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ForeignSymbolName(Box<[u8]>);

impl ForeignSymbolName {
    fn from_validated_decoded_literal(value: String) -> Self {
        Self(value.into_bytes().into_boxed_slice())
    }

    /// Returns the exact decoded symbol bytes.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    /// Returns the exact decoded UTF-8 view.
    ///
    /// This view may contain control characters and delimiter-significant
    /// punctuation. Use [`std::fmt::Display`] for reader-facing text that must
    /// remain unambiguous and confined to one line.
    pub fn as_str(&self) -> &str {
        std::str::from_utf8(&self.0)
            .expect("foreign source literals decode to valid UTF-8 symbol bytes")
    }
}

/// Renders exact symbol text in an unambiguous reader-facing form.
///
/// Ordinary Unicode remains readable. Characters that could split a diagnostic
/// or become ambiguous inside quoted metadata use the same lossless escapes as
/// Lace string literals. This presentation is deliberately distinct from the
/// byte identity exposed by [`ForeignSymbolName::as_bytes`].
impl fmt::Display for ForeignSymbolName {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        escaped_metadata_text(self.as_str()).fmt(formatter)
    }
}

/// Returns a lossless reader-facing view of decoded metadata text.
///
/// Metadata validation needs exact decoded identity, while diagnostics and
/// dumps need delimiter-safe single-line text. Keeping the latter as a display
/// adapter avoids allocating or accidentally replacing the authoritative value.
pub(crate) fn escaped_metadata_text(text: &str) -> impl fmt::Display + '_ {
    struct EscapedMetadataText<'text>(&'text str);

    impl fmt::Display for EscapedMetadataText<'_> {
        fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            for character in self.0.chars() {
                match character {
                    '\\' => formatter.write_str("\\\\")?,
                    '"' => formatter.write_str("\\\"")?,
                    '`' => formatter.write_str("\\u{60}")?,
                    '\n' => formatter.write_str("\\n")?,
                    '\r' => formatter.write_str("\\r")?,
                    '\t' => formatter.write_str("\\t")?,
                    '\0' => formatter.write_str("\\0")?,
                    '\u{2028}' => formatter.write_str("\\u{2028}")?,
                    '\u{2029}' => formatter.write_str("\\u{2029}")?,
                    control if control.is_control() => {
                        write!(formatter, "\\u{{{:x}}}", control as u32)?;
                    }
                    ordinary => formatter.write_char(ordinary)?,
                }
            }
            Ok(())
        }
    }

    EscapedMetadataText(text)
}

/// Validated linkage metadata for one foreign declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedForeignLinkage {
    target_description: TargetDescription,
    calling_convention: ForeignCallingConvention,
    symbol: ForeignSymbolName,
    clause_span: Span,
    calling_convention_span: Span,
    symbol_span: Span,
}

impl CheckedForeignLinkage {
    /// Validates decoded linkage and seals it as target-supported evidence.
    pub(crate) fn validate(
        target_description: TargetDescription,
        calling_convention: DecodedMetadataLiteral,
        symbol: DecodedMetadataLiteral,
        clause_span: Span,
        calling_convention_span: Span,
        symbol_span: Span,
    ) -> Result<Self, ForeignLinkageValidationError> {
        let calling_convention = match calling_convention.value() {
            "C" => ForeignCallingConvention::C,
            unknown => {
                return Err(ForeignLinkageValidationError::UnknownCallingConvention(
                    unknown.to_owned(),
                ));
            }
        };
        if !target_description
            .supported_foreign_calling_conventions()
            .contains(&calling_convention)
            || target_description.c_abi().is_none()
        {
            return Err(
                ForeignLinkageValidationError::UnsupportedCallingConvention { calling_convention },
            );
        }
        if symbol.value().is_empty() {
            return Err(ForeignLinkageValidationError::EmptySymbol);
        }
        if let Some((relative_start, relative_end)) = symbol.first_nul_range() {
            return Err(ForeignLinkageValidationError::NulSymbol {
                relative_start,
                relative_end,
            });
        }
        let symbol = ForeignSymbolName::from_validated_decoded_literal(symbol.into_value());
        Ok(Self {
            target_description,
            calling_convention,
            symbol,
            clause_span,
            calling_convention_span,
            symbol_span,
        })
    }

    /// Returns the exact target evidence used to admit this convention.
    pub fn target_description(&self) -> TargetDescription {
        self.target_description
    }

    /// Returns the canonical target-supported calling convention.
    pub fn calling_convention(&self) -> ForeignCallingConvention {
        self.calling_convention
    }

    /// Returns the exact decoded external symbol bytes.
    pub fn symbol(&self) -> &ForeignSymbolName {
        &self.symbol
    }

    /// Returns the complete source linkage-clause extent.
    pub fn clause_span(&self) -> Span {
        self.clause_span
    }

    /// Returns the source literal that selected the calling convention.
    pub fn calling_convention_span(&self) -> Span {
        self.calling_convention_span
    }

    /// Returns the source literal that supplied the external symbol.
    pub fn symbol_span(&self) -> Span {
        self.symbol_span
    }
}

/// Failure to turn decoded metadata into target-supported linkage evidence.
pub(crate) enum ForeignLinkageValidationError {
    UnknownCallingConvention(String),
    UnsupportedCallingConvention {
        calling_convention: ForeignCallingConvention,
    },
    EmptySymbol,
    NulSymbol {
        relative_start: usize,
        relative_end: usize,
    },
}

/// Target representation of one non-`Unit` foreign ABI value.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ForeignABIValueType {
    /// A target-owned signed or unsigned integer carrier.
    Integer(ABIIntegerLayout),
    /// A target-owned C-compatible object pointer.
    Pointer(ABIPointerLayout),
}

/// ABI result representation after exact `Unit` normalization.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ForeignABIResult {
    /// The logical result is exactly `Unit` and produces no ABI value.
    Void,
    /// The logical result is returned directly in one ABI value slot.
    Direct(ForeignABIValueType),
}

/// Physical projection contributed by one logical foreign parameter.
///
/// Ordinary values contribute one direct slot. A byte-region capability
/// remains one logical parameter while expanding to adjacent address and
/// length slots only at this ABI boundary.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ForeignABIParameterProjection {
    /// The complete ordinary logical value.
    Direct,
    /// The call-scoped address of the selected byte extent.
    ByteRegionAddress,
    /// The selected extent measured in bytes as target `C.Size`.
    ByteRegionCount,
}

/// One materialized ABI parameter and its logical source position.
///
/// Ordinals are intentionally retained even when earlier `Unit` parameters
/// disappeared.  A future call lowerer can therefore evaluate every logical
/// operand in source order and project only the materialized slots afterward.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ForeignABIParameterSlot {
    logical_parameter_ordinal: usize,
    projection: ForeignABIParameterProjection,
    abi_type: ForeignABIValueType,
}

impl ForeignABIParameterSlot {
    pub(crate) fn new(logical_parameter_ordinal: usize, abi_type: ForeignABIValueType) -> Self {
        Self {
            logical_parameter_ordinal,
            projection: ForeignABIParameterProjection::Direct,
            abi_type,
        }
    }

    pub(crate) fn byte_region(
        logical_parameter_ordinal: usize,
        projection: ForeignABIParameterProjection,
        abi_type: ForeignABIValueType,
    ) -> Self {
        assert!(
            matches!(
                projection,
                ForeignABIParameterProjection::ByteRegionAddress
                    | ForeignABIParameterProjection::ByteRegionCount
            ),
            "region slot construction requires one region projection",
        );
        Self {
            logical_parameter_ordinal,
            projection,
            abi_type,
        }
    }

    /// Returns the corresponding parameter position in the logical signature.
    pub fn logical_parameter_ordinal(self) -> usize {
        self.logical_parameter_ordinal
    }

    /// Returns the physical projection selected from the logical argument.
    pub const fn projection(self) -> ForeignABIParameterProjection {
        self.projection
    }

    /// Returns the target representation of the materialized slot.
    pub fn abi_type(self) -> ForeignABIValueType {
        self.abi_type
    }
}

/// Ordinal-bearing target lowering view of one foreign signature.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ForeignABILoweringSignature {
    parameters: Box<[ForeignABIParameterSlot]>,
    result: ForeignABIResult,
}

impl ForeignABILoweringSignature {
    fn new(parameters: Vec<ForeignABIParameterSlot>, result: ForeignABIResult) -> Self {
        Self {
            parameters: parameters.into_boxed_slice(),
            result,
        }
    }

    /// Returns materialized ABI slots in logical parameter order.
    pub fn parameters(&self) -> &[ForeignABIParameterSlot] {
        &self.parameters
    }

    /// Returns the normalized ABI result representation.
    pub fn result(&self) -> ForeignABIResult {
        self.result
    }

    pub(crate) fn derive_compatibility_signature(&self) -> ForeignABICompatibilitySignature {
        ForeignABICompatibilitySignature {
            parameter_types: self
                .parameters
                .iter()
                .map(|parameter| parameter.abi_type())
                .collect::<Vec<_>>()
                .into_boxed_slice(),
            result: self.result,
        }
    }
}

/// Logical location of a type rejected by foreign ABI classification.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ForeignABITypePosition {
    Parameter(usize),
    Result,
}

/// Why one resolved logical type cannot cross the selected foreign ABI.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ForeignABITypeFailure {
    /// An earlier diagnostic already poisoned the type; do not diagnose twice.
    Poisoned,
    /// A rigid type parameter lacks foreign-representation evidence.
    UnprovenRigidParameter,
    /// A valid Lace type lies outside the admitted direct ABI carrier set.
    NotRepresentable,
    /// Authenticated semantic identity lacks corresponding selected-target facts.
    MissingTargetFacts,
}

/// Structured rejection of one logical foreign-signature type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ForeignABITypeError {
    position: ForeignABITypePosition,
    checked_type: CheckedTypeTerm,
    failure: ForeignABITypeFailure,
}

impl ForeignABITypeError {
    pub(crate) fn position(self) -> ForeignABITypePosition {
        self.position
    }

    pub(crate) fn checked_type(self) -> CheckedTypeTerm {
        self.checked_type
    }

    pub(crate) fn failure(self) -> ForeignABITypeFailure {
        self.failure
    }
}

/// Derives the lowering view from exact semantic type evidence.
fn derive_abi_lowering_signature(
    logical: &CallableSignature,
    types: &TypeStore,
    target: TargetDescription,
) -> Result<ForeignABILoweringSignature, Vec<ForeignABITypeError>> {
    let mut errors = Vec::new();
    let mut parameters = Vec::new();
    for (ordinal, parameter) in logical.parameters().iter().enumerate() {
        if types
            .foreign_byte_region_kind(parameter.checked_type())
            .is_some()
        {
            let Some((c_abi, byte_regions)) = target
                .c_abi()
                .and_then(|c_abi| c_abi.byte_regions().map(|regions| (c_abi, regions)))
            else {
                errors.push(ForeignABITypeError {
                    position: ForeignABITypePosition::Parameter(ordinal),
                    checked_type: parameter.checked_type(),
                    failure: ForeignABITypeFailure::MissingTargetFacts,
                });
                continue;
            };
            assert_eq!(
                byte_regions.addressable_byte_bit_width(),
                8,
                "published byte-region capability must preserve Lace Byte values one-for-one",
            );
            parameters.push(ForeignABIParameterSlot::byte_region(
                ordinal,
                ForeignABIParameterProjection::ByteRegionAddress,
                ForeignABIValueType::Pointer(c_abi.pointer()),
            ));
            parameters.push(ForeignABIParameterSlot::byte_region(
                ordinal,
                ForeignABIParameterProjection::ByteRegionCount,
                ForeignABIValueType::Integer(c_abi.size()),
            ));
            continue;
        }
        match classify_direct_abi_type(parameter.checked_type(), types, target) {
            Ok(None) => {}
            Ok(Some(abi_type)) => parameters.push(ForeignABIParameterSlot::new(ordinal, abi_type)),
            Err(failure) => errors.push(ForeignABITypeError {
                position: ForeignABITypePosition::Parameter(ordinal),
                checked_type: parameter.checked_type(),
                failure,
            }),
        }
    }
    let result = match classify_direct_abi_type(logical.return_type(), types, target) {
        Ok(None) => ForeignABIResult::Void,
        Ok(Some(abi_type)) => ForeignABIResult::Direct(abi_type),
        Err(failure) => {
            errors.push(ForeignABITypeError {
                position: ForeignABITypePosition::Result,
                checked_type: logical.return_type(),
                failure,
            });
            // The placeholder never escapes when `errors` is nonempty.
            ForeignABIResult::Void
        }
    };

    if errors.is_empty() {
        Ok(ForeignABILoweringSignature::new(parameters, result))
    } else {
        Err(errors)
    }
}

/// Classifies direct foreign traffic without interpreting type spellings.
///
/// Exact `Unit` is the one non-object case. Every materialized value must carry
/// a [`TypeStore`] foreign-object witness, after which the selected target maps
/// its authenticated carrier identity to physical ABI facts.
fn classify_direct_abi_type(
    checked_type: CheckedTypeTerm,
    types: &TypeStore,
    target: TargetDescription,
) -> Result<Option<ForeignABIValueType>, ForeignABITypeFailure> {
    if checked_type == types.unit() {
        return Ok(None);
    }
    let classification = types
        .classify_foreign_object_type(checked_type)
        .expect("a foreign signature type belongs to its active semantic store");
    let representation = match classification {
        ForeignObjectTypeClassification::Proven(witness) => witness.representation(),
        ForeignObjectTypeClassification::Poisoned => {
            return Err(ForeignABITypeFailure::Poisoned);
        }
        ForeignObjectTypeClassification::UnprovenRigidParameter { .. } => {
            return Err(ForeignABITypeFailure::UnprovenRigidParameter);
        }
        ForeignObjectTypeClassification::NotRepresentable => {
            return Err(ForeignABITypeFailure::NotRepresentable);
        }
    };
    match representation {
        ForeignObjectRepresentation::TargetCarrier(TargetCarrier::CInt) => target
            .c_abi()
            .map(|abi| Some(ForeignABIValueType::Integer(abi.int())))
            .ok_or(ForeignABITypeFailure::MissingTargetFacts),
        ForeignObjectRepresentation::TargetCarrier(TargetCarrier::CSize) => target
            .c_abi()
            .map(|abi| Some(ForeignABIValueType::Integer(abi.size())))
            .ok_or(ForeignABITypeFailure::MissingTargetFacts),
        ForeignObjectRepresentation::TargetCarrier(TargetCarrier::POSIXSSize) => target
            .posix_abi()
            .map(|abi| Some(ForeignABIValueType::Integer(abi.ssize())))
            .ok_or(ForeignABITypeFailure::MissingTargetFacts),
        ForeignObjectRepresentation::TargetCarrier(TargetCarrier::CRawPointer)
        | ForeignObjectRepresentation::TargetPointer(_) => target
            .c_abi()
            .map(|abi| Some(ForeignABIValueType::Pointer(abi.pointer())))
            .ok_or(ForeignABITypeFailure::MissingTargetFacts),
    }
}

/// Ordinal-free ABI shape used by later symbol compatibility checking.
///
/// Unlike [`ForeignABILoweringSignature`], this value says only what crosses
/// the ABI. It must not be used to drive argument evaluation or reconstruct
/// the logical callable signature.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ForeignABICompatibilitySignature {
    parameter_types: Box<[ForeignABIValueType]>,
    result: ForeignABIResult,
}

impl ForeignABICompatibilitySignature {
    /// Returns materialized ABI parameter types without logical ordinals.
    pub fn parameter_types(&self) -> &[ForeignABIValueType] {
        &self.parameter_types
    }

    /// Returns the normalized ABI result representation.
    pub fn result(&self) -> ForeignABIResult {
        self.result
    }
}

/// Source metadata for one logical foreign-function parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ForeignFunctionParameter {
    logical_ordinal: usize,
    external_label: Option<String>,
    internal_name: String,
    span: Span,
    external_label_span: Option<Span>,
    internal_name_span: Span,
    type_span: Span,
    checked_type: CheckedTypeTerm,
}

impl ForeignFunctionParameter {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        logical_ordinal: usize,
        external_label: Option<String>,
        internal_name: String,
        span: Span,
        external_label_span: Option<Span>,
        internal_name_span: Span,
        type_span: Span,
        checked_type: CheckedTypeTerm,
    ) -> Self {
        Self {
            logical_ordinal,
            external_label,
            internal_name,
            span,
            external_label_span,
            internal_name_span,
            type_span,
            checked_type,
        }
    }

    /// Returns this parameter's position in the logical callable signature.
    pub fn logical_ordinal(&self) -> usize {
        self.logical_ordinal
    }

    /// Returns the external call label, including keyword-shaped labels.
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the declaration-local binding spelling.
    pub fn internal_name(&self) -> &str {
        &self.internal_name
    }

    /// Returns the complete parameter source extent.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the external label's source span when one was written.
    pub fn external_label_span(&self) -> Option<Span> {
        self.external_label_span
    }

    /// Returns the internal parameter name's source span.
    pub fn internal_name_span(&self) -> Span {
        self.internal_name_span
    }

    /// Returns the required type annotation expression span.
    pub fn type_span(&self) -> Span {
        self.type_span
    }

    /// Returns the canonical logical parameter type.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// Sealed, identity-free authority to bind one foreign declaration.
///
/// Only semantic preflight can construct this value. Construction couples the
/// logical signature to its source metadata, validated linkage, and ABI views;
/// the later batch commit adds identities but performs no fallible checking.
pub(crate) struct ValidatedForeignFunctionDraft {
    domain: DeclarationSyntaxDomain,
    module: ModuleID,
    declaration_scope: ScopeID,
    code_block_index: usize,
    declaration_span: Span,
    name: String,
    name_span: Span,
    signature_span: Span,
    terminator_span: Span,
    parameters: Vec<ForeignFunctionParameter>,
    signature: CallableSignature,
    linkage: CheckedForeignLinkage,
    abi_lowering_signature: ForeignABILoweringSignature,
}

impl ValidatedForeignFunctionDraft {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn seal(
        domain: DeclarationSyntaxDomain,
        module: ModuleID,
        declaration_scope: ScopeID,
        code_block_index: usize,
        declaration_span: Span,
        name: String,
        name_span: Span,
        signature_span: Span,
        terminator_span: Span,
        parameters: Vec<ForeignFunctionParameter>,
        signature: CallableSignature,
        linkage: CheckedForeignLinkage,
        types: &TypeStore,
    ) -> Result<Self, Vec<ForeignABITypeError>> {
        assert_eq!(
            signature.effects(),
            CallableEffects::UNSAFE,
            "validated foreign declarations always require explicit unsafe authorization",
        );
        assert_eq!(
            parameters.len(),
            signature.parameters().len(),
            "foreign parameter metadata parallels the logical signature",
        );
        for (ordinal, (metadata, logical)) in
            parameters.iter().zip(signature.parameters()).enumerate()
        {
            assert_eq!(metadata.logical_ordinal(), ordinal);
            assert_eq!(metadata.external_label(), logical.external_label());
            assert_eq!(metadata.checked_type(), logical.checked_type());
        }
        let abi_lowering_signature =
            derive_abi_lowering_signature(&signature, types, linkage.target_description())?;
        Ok(Self {
            domain,
            module,
            declaration_scope,
            code_block_index,
            declaration_span,
            name,
            name_span,
            signature_span,
            terminator_span,
            parameters,
            signature,
            linkage,
            abi_lowering_signature,
        })
    }

    pub(crate) fn domain(&self) -> DeclarationSyntaxDomain {
        self.domain
    }

    pub(crate) fn module(&self) -> ModuleID {
        self.module
    }

    pub(crate) fn declaration_scope(&self) -> ScopeID {
        self.declaration_scope
    }

    pub(crate) fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    pub(crate) fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    pub(crate) fn name_span(&self) -> Span {
        self.name_span
    }

    pub(crate) fn signature(&self) -> &CallableSignature {
        &self.signature
    }
}

/// Complete semantic evidence for one admitted foreign function.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedForeignFunction {
    id: ForeignFunctionID,
    declaration: DeclRef,
    module: ModuleID,
    code_block_index: usize,
    declaration_span: Span,
    name_span: Span,
    signature_span: Span,
    terminator_span: Span,
    parameters: Box<[ForeignFunctionParameter]>,
    signature: CallableSignature,
    linkage: CheckedForeignLinkage,
    abi_lowering_signature: ForeignABILoweringSignature,
    compatibility_signature: ForeignABICompatibilitySignature,
}

impl CheckedForeignFunction {
    fn from_validated_draft(
        id: ForeignFunctionID,
        declaration: DeclRef,
        draft: &ValidatedForeignFunctionDraft,
    ) -> Self {
        assert!(draft.module.belongs_to(id.program));
        assert!(declaration.belongs_to_program(id.program));
        let abi_lowering_signature = draft.abi_lowering_signature.clone();
        let compatibility_signature = abi_lowering_signature.derive_compatibility_signature();
        Self {
            id,
            declaration,
            module: draft.module,
            code_block_index: draft.code_block_index,
            declaration_span: draft.declaration_span,
            name_span: draft.name_span,
            signature_span: draft.signature_span,
            terminator_span: draft.terminator_span,
            parameters: draft.parameters.clone().into_boxed_slice(),
            signature: draft.signature.clone(),
            linkage: draft.linkage.clone(),
            abi_lowering_signature,
            compatibility_signature,
        }
    }

    /// Returns this function's store identity.
    pub fn id(&self) -> ForeignFunctionID {
        self.id
    }

    /// Returns the exact declaration published to ordinary lookup.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the logical module that owns this declaration.
    pub fn module(&self) -> ModuleID {
        self.module
    }

    /// Returns the document-local code-block index containing the declaration.
    pub fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the complete declaration extent.
    pub fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// Returns the declared Lace name's span.
    pub fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the callable signature's source extent.
    pub fn signature_span(&self) -> Span {
        self.signature_span
    }

    /// Returns the required semicolon's span.
    pub fn terminator_span(&self) -> Span {
        self.terminator_span
    }

    /// Returns source metadata for every logical parameter, including `Unit`.
    pub fn parameters(&self) -> &[ForeignFunctionParameter] {
        &self.parameters
    }

    /// Returns the logical Lace callable signature without ABI normalization.
    pub fn signature(&self) -> &CallableSignature {
        &self.signature
    }

    /// Returns validated target linkage evidence.
    pub fn linkage(&self) -> &CheckedForeignLinkage {
        &self.linkage
    }

    /// Returns the ordinal-bearing ABI lowering view.
    pub fn abi_lowering_signature(&self) -> &ForeignABILoweringSignature {
        &self.abi_lowering_signature
    }

    /// Returns the ordinal-free ABI compatibility view.
    pub fn abi_compatibility_signature(&self) -> &ForeignABICompatibilitySignature {
        &self.compatibility_signature
    }
}

/// Program-owned inventory of checked foreign declarations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ForeignFunctionStore {
    program: SemanticProgramID,
    declarations: Vec<CheckedForeignFunction>,
}

impl ForeignFunctionStore {
    pub(crate) fn new(program: SemanticProgramID) -> Self {
        Self {
            program,
            declarations: Vec::new(),
        }
    }

    /// Commits one completely validated batch through a declaration binder.
    ///
    /// IDs are minted here and cannot be supplied by the caller. `bind` is the
    /// sole bridge to the declaration index and accepts the same sealed draft,
    /// so store entries and declaration content are created in one infallible
    /// pass after all source validation has finished.
    pub(crate) fn commit_validated_batch(
        &mut self,
        drafts: Vec<ValidatedForeignFunctionDraft>,
        mut bind: impl FnMut(ForeignFunctionID, &ValidatedForeignFunctionDraft) -> DeclRef,
    ) -> Vec<CheckedForeignFunction> {
        let mut committed = Vec::with_capacity(drafts.len());
        for draft in drafts {
            let id = ForeignFunctionID::new(self.program, self.declarations.len());
            let declaration = bind(id, &draft);
            assert!(declaration.belongs_to_program(self.program));
            let checked = CheckedForeignFunction::from_validated_draft(id, declaration, &draft);
            self.declarations.push(checked.clone());
            committed.push(checked);
        }
        committed
    }

    /// Returns the number of admitted foreign declarations.
    pub fn declaration_count(&self) -> usize {
        self.declarations.len()
    }

    /// Returns one same-program checked declaration.
    pub fn get(&self, id: ForeignFunctionID) -> Option<&CheckedForeignFunction> {
        id.belongs_to_program(self.program)
            .then(|| self.declarations.get(id.index()))
            .flatten()
    }

    /// Iterates declarations in kind-local source discovery order.
    pub fn declarations(&self) -> impl Iterator<Item = &CheckedForeignFunction> {
        self.declarations.iter()
    }
}

/// HIR module-inventory presentation of one checked foreign function.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRForeignFunction {
    declaration: CheckedForeignFunction,
}

impl HIRForeignFunction {
    pub(crate) fn from_checked(declaration: &CheckedForeignFunction) -> Self {
        Self {
            declaration: declaration.clone(),
        }
    }

    /// Returns the complete checked declaration behind this HIR presentation.
    pub(crate) fn checked_declaration(&self) -> &CheckedForeignFunction {
        &self.declaration
    }

    /// Returns the exact foreign-function store identity.
    pub fn foreign_function(&self) -> ForeignFunctionID {
        self.declaration.id()
    }

    /// Returns the declaration reference used by lookup and calls.
    pub fn declaration(&self) -> DeclRef {
        self.declaration.declaration()
    }

    /// Returns the complete source declaration extent.
    pub fn declaration_span(&self) -> Span {
        self.declaration.declaration_span()
    }

    /// Returns the declared Lace name's exact source span.
    pub fn name_span(&self) -> Span {
        self.declaration.name_span()
    }

    /// Returns the logical callable signature's source extent.
    pub fn signature_span(&self) -> Span {
        self.declaration.signature_span()
    }

    /// Returns the required bodyless semicolon's source span.
    pub fn terminator_span(&self) -> Span {
        self.declaration.terminator_span()
    }

    /// Returns metadata for every logical source parameter.
    pub fn parameters(&self) -> &[ForeignFunctionParameter] {
        self.declaration.parameters()
    }

    /// Returns the unnormalized logical Lace signature.
    pub fn signature(&self) -> &CallableSignature {
        self.declaration.signature()
    }

    /// Returns the validated linkage metadata.
    pub fn linkage(&self) -> &CheckedForeignLinkage {
        self.declaration.linkage()
    }

    /// Returns the ordinal-bearing ABI lowering view.
    pub fn abi_lowering_signature(&self) -> &ForeignABILoweringSignature {
        self.declaration.abi_lowering_signature()
    }

    /// Returns the ordinal-free ABI compatibility view.
    pub fn abi_compatibility_signature(&self) -> &ForeignABICompatibilitySignature {
        self.declaration.abi_compatibility_signature()
    }
}

/// Failure to decode one static metadata string literal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct MetadataLiteralDecodeError {
    relative_start: usize,
    relative_end: usize,
    message: &'static str,
}

/// Decoded metadata together with the first exact NUL source range, if any.
///
/// Linker symbol names reject NUL bytes. Retaining the producing source range
/// here distinguishes a raw scalar from `\0` and `\u{0}` without reverse
/// mapping a decoded string.
pub(crate) struct DecodedMetadataLiteral {
    value: String,
    first_nul_range: Option<(usize, usize)>,
}

impl DecodedMetadataLiteral {
    pub(crate) fn value(&self) -> &str {
        &self.value
    }

    pub(crate) fn into_value(self) -> String {
        self.value
    }

    pub(crate) fn first_nul_range(&self) -> Option<(usize, usize)> {
        self.first_nul_range
    }
}

impl MetadataLiteralDecodeError {
    fn new(relative_start: usize, relative_end: usize, message: &'static str) -> Self {
        Self {
            relative_start,
            relative_end,
            message,
        }
    }

    pub(crate) fn relative_start(&self) -> usize {
        self.relative_start
    }

    pub(crate) fn relative_end(&self) -> usize {
        self.relative_end
    }

    pub(crate) fn message(&self) -> &'static str {
        self.message
    }
}

/// Decodes the deliberately small metadata-literal escape vocabulary.
///
/// Offsets in an error include the opening quote so the checker can derive an
/// exact source subspan without asking the syntax layer to interpret escapes.
pub(crate) fn decode_metadata_literal(
    spelling: &str,
) -> Result<DecodedMetadataLiteral, MetadataLiteralDecodeError> {
    debug_assert!(spelling.starts_with('"') && spelling.ends_with('"'));
    let content_end = spelling.len().saturating_sub(1);
    let mut cursor = 1;
    let mut decoded = String::new();
    let mut first_nul_range = None;

    while cursor < content_end {
        let character = spelling[cursor..content_end]
            .chars()
            .next()
            .expect("cursor before the closing quote begins one character");
        if character != '\\' {
            decoded.push(character);
            if character == '\0' && first_nul_range.is_none() {
                first_nul_range = Some((cursor, cursor + character.len_utf8()));
            }
            cursor += character.len_utf8();
            continue;
        }

        let escape_start = cursor;
        cursor += 1;
        if cursor >= content_end {
            return Err(MetadataLiteralDecodeError::new(
                escape_start,
                cursor,
                "incomplete escape sequence in foreign metadata",
            ));
        }
        let escape = spelling[cursor..content_end]
            .chars()
            .next()
            .expect("an escape introducer is followed by one character");
        cursor += escape.len_utf8();
        match escape {
            '\\' => decoded.push('\\'),
            '"' => decoded.push('"'),
            '\'' => decoded.push('\''),
            'n' => decoded.push('\n'),
            'r' => decoded.push('\r'),
            't' => decoded.push('\t'),
            '0' => {
                decoded.push('\0');
                first_nul_range.get_or_insert((escape_start, cursor));
            }
            'u' => {
                if cursor >= content_end || spelling.as_bytes()[cursor] != b'{' {
                    return Err(MetadataLiteralDecodeError::new(
                        escape_start,
                        cursor,
                        "Unicode escape must use `\\u{...}` form",
                    ));
                }
                cursor += 1;
                let digits_start = cursor;
                while cursor < content_end && spelling.as_bytes()[cursor] != b'}' {
                    let digit = spelling[cursor..content_end]
                        .chars()
                        .next()
                        .expect("a Unicode escape cursor begins one scalar");
                    if !digit.is_ascii_hexdigit() {
                        return Err(MetadataLiteralDecodeError::new(
                            cursor,
                            cursor + digit.len_utf8(),
                            "Unicode escape contains a non-hexadecimal digit",
                        ));
                    }
                    cursor += digit.len_utf8();
                }
                if cursor >= content_end {
                    return Err(MetadataLiteralDecodeError::new(
                        escape_start,
                        cursor,
                        "Unicode escape is missing its closing `}`",
                    ));
                }
                if cursor == digits_start {
                    return Err(MetadataLiteralDecodeError::new(
                        escape_start,
                        cursor + 1,
                        "Unicode escape cannot be empty",
                    ));
                }
                let scalar_value = u32::from_str_radix(&spelling[digits_start..cursor], 16)
                    .map_err(|_| {
                        MetadataLiteralDecodeError::new(
                            escape_start,
                            cursor + 1,
                            "Unicode escape is above U+10FFFF",
                        )
                    })?;
                if scalar_value > 0x10_ffff {
                    return Err(MetadataLiteralDecodeError::new(
                        escape_start,
                        cursor + 1,
                        "Unicode escape is above U+10FFFF",
                    ));
                }
                let Some(scalar) = char::from_u32(scalar_value) else {
                    return Err(MetadataLiteralDecodeError::new(
                        escape_start,
                        cursor + 1,
                        "Unicode escape does not denote a scalar value",
                    ));
                };
                decoded.push(scalar);
                cursor += 1;
                if scalar == '\0' && first_nul_range.is_none() {
                    first_nul_range = Some((escape_start, cursor));
                }
            }
            _ => {
                return Err(MetadataLiteralDecodeError::new(
                    escape_start,
                    cursor,
                    "unknown escape in foreign linkage string",
                ));
            }
        }
    }

    Ok(DecodedMetadataLiteral {
        value: decoded,
        first_nul_range,
    })
}

#[cfg(test)]
mod tests {
    use super::decode_metadata_literal;

    #[test]
    fn metadata_decoder_preserves_utf8_and_decodes_the_closed_escape_set() {
        let decoded = decode_metadata_literal(r#""é\u{e9}\\\"\'\n\r\t""#)
            .expect("the documented escape vocabulary should decode");
        assert_eq!(decoded.value(), "éé\\\"'\n\r\t");
    }

    #[test]
    fn metadata_decoder_rejects_invalid_unicode_and_unknown_escapes() {
        for spelling in [r#""\u{}""#, r#""\u{d800}""#, r#""\u{110000}""#, r#""\q""#] {
            assert!(decode_metadata_literal(spelling).is_err());
        }
    }
}
