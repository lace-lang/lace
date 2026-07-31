//! Phase-neutral foreign ABI and exact-symbol contracts.
//!
//! A foreign declaration has source-specific identity and provenance in each
//! program representation, but the ABI facts checked for that declaration do
//! not. Integer and pointer layouts come from the selected target, direct Unit
//! normalization produces an ordinal-bearing lowering view and an
//! ordinal-free compatibility view, and exact symbol bytes identify the
//! external entity. Planning, monomorphic publication, LLVM lowering, and link
//! diagnostics must consume those same values rather than reconstructing them
//! from a generic-LIR declaration or source spelling.
//!
//! This module therefore owns only immutable values with no program-owned IDs
//! or source spans. Generic LIR continues to own its logical declaration,
//! parameter, and linkage-source records; later phases may copy these contracts
//! while minting their own callable identities. The legacy `GenericLIR...`
//! aliases at the end preserve the existing public API while clients migrate
//! to names that accurately describe the contracts' phase-neutral meaning.

use std::fmt::{self, Write as _};

use lace_target::{
    ABIIntegerLayout, ABIPointerLayout, ForeignCallingConvention, TargetDescription,
};

/// Exact decoded bytes identifying one external symbol.
///
/// Symbol identity is byte-oriented even though the initial source spelling
/// decodes to UTF-8. Keeping it distinct from a Lace identifier prevents later
/// phases from applying identifier normalization or source-name equality to an
/// external entity.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct LIRForeignSymbolName(Box<[u8]>);

impl LIRForeignSymbolName {
    /// Copies symbol bytes already admitted by semantic checking.
    pub(crate) fn from_checked_bytes(bytes: &[u8]) -> Self {
        Self(bytes.into())
    }

    /// Returns the exact bytes identifying the external symbol.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    /// Returns the exact decoded UTF-8 view admitted by the initial surface.
    pub fn as_str(&self) -> &str {
        std::str::from_utf8(&self.0)
            .expect("checked foreign symbol bytes remain valid UTF-8 in LIR")
    }
}

/// Renders exact symbol bytes without allowing metadata to split dump lines.
impl fmt::Display for LIRForeignSymbolName {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        for character in self.as_str().chars() {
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

/// Target representation of one materialized foreign ABI value.
///
/// The layouts are sealed compiler-neutral target facts. Pointee identity and
/// logical carrier identity remain in the representation-specific logical
/// signature.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum LIRForeignABIValueType {
    /// A signed or unsigned target-owned integer carrier.
    Integer(ABIIntegerLayout),
    /// A target-owned C-compatible object pointer.
    Pointer(ABIPointerLayout),
}

/// ABI result representation after direct logical Unit normalization.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum LIRForeignABIResult {
    /// The logical result is Unit and contributes no ABI value.
    Void,
    /// The logical result produces one direct ABI value.
    Direct(LIRForeignABIValueType),
}

/// Physical projection contributed by one logical foreign argument.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum LIRForeignABIParameterProjection {
    /// One complete ordinary logical value.
    Direct,
    /// The address of a call-scoped selected byte extent.
    ByteRegionAddress,
    /// The selected extent as a target-sized C byte count.
    ByteRegionCount,
}

/// One materialized ABI parameter and its logical source position.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LIRForeignABIParameterSlot {
    pub(crate) logical_parameter_ordinal: usize,
    pub(crate) projection: LIRForeignABIParameterProjection,
    pub(crate) abi_type: LIRForeignABIValueType,
}

impl LIRForeignABIParameterSlot {
    /// Returns the corresponding position in the complete logical signature.
    pub const fn logical_parameter_ordinal(self) -> usize {
        self.logical_parameter_ordinal
    }

    /// Returns the physical projection selected from the logical argument.
    pub const fn projection(self) -> LIRForeignABIParameterProjection {
        self.projection
    }

    /// Returns the target representation of this materialized ABI slot.
    pub const fn abi_type(self) -> LIRForeignABIValueType {
        self.abi_type
    }
}

/// Ordinal-bearing target lowering view of one foreign signature.
///
/// Logical ordinals survive Unit erasure so call lowering can evaluate every
/// source operand in order and then select only the materialized ABI values.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct LIRForeignABILoweringSignature {
    pub(crate) parameters: Box<[LIRForeignABIParameterSlot]>,
    pub(crate) result: LIRForeignABIResult,
}

impl LIRForeignABILoweringSignature {
    /// Returns materialized slots in ascending logical-parameter order.
    pub fn parameters(&self) -> &[LIRForeignABIParameterSlot] {
        &self.parameters
    }

    /// Returns the normalized ABI result representation.
    pub const fn result(&self) -> LIRForeignABIResult {
        self.result
    }
}

/// Ordinal-free ABI shape used to compare declarations of one exact symbol.
///
/// This view cannot drive argument evaluation or reconstruct a logical
/// callable type. It says only which values cross the selected target ABI.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct LIRForeignABICompatibilitySignature {
    pub(crate) parameter_types: Box<[LIRForeignABIValueType]>,
    pub(crate) result: LIRForeignABIResult,
}

impl LIRForeignABICompatibilitySignature {
    /// Returns materialized ABI parameter types without logical ordinals.
    pub fn parameter_types(&self) -> &[LIRForeignABIValueType] {
        &self.parameter_types
    }

    /// Returns the normalized ABI result representation.
    pub const fn result(&self) -> LIRForeignABIResult {
        self.result
    }
}

/// Complete checked compatibility contract for one exact external symbol.
///
/// Distinct Lace declarations and later-phase callable identities may carry
/// equal values of this type. Equality authorizes native declaration sharing;
/// it does not merge their logical identities or callable signatures.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct LIRForeignSymbolContract {
    pub(crate) symbol: LIRForeignSymbolName,
    pub(crate) target_description: TargetDescription,
    pub(crate) calling_convention: ForeignCallingConvention,
    pub(crate) compatibility_signature: LIRForeignABICompatibilitySignature,
}

impl LIRForeignSymbolContract {
    /// Returns the exact decoded external symbol bytes.
    pub fn symbol(&self) -> &LIRForeignSymbolName {
        &self.symbol
    }

    /// Returns the selected target evidence used to admit this contract.
    pub const fn target_description(&self) -> TargetDescription {
        self.target_description
    }

    /// Returns the target-supported foreign calling convention.
    pub const fn calling_convention(&self) -> ForeignCallingConvention {
        self.calling_convention
    }

    /// Returns the ordinal-free ABI compatibility view.
    pub const fn compatibility_signature(&self) -> &LIRForeignABICompatibilitySignature {
        &self.compatibility_signature
    }
}

/// Backward-compatible name for [`LIRForeignSymbolName`].
pub type GenericLIRForeignSymbolName = LIRForeignSymbolName;
/// Backward-compatible name for [`LIRForeignABIValueType`].
pub type GenericLIRForeignABIValueType = LIRForeignABIValueType;
/// Backward-compatible name for [`LIRForeignABIResult`].
pub type GenericLIRForeignABIResult = LIRForeignABIResult;
/// Backward-compatible name for [`LIRForeignABIParameterSlot`].
pub type GenericLIRForeignABIParameterSlot = LIRForeignABIParameterSlot;
/// Backward-compatible name for [`LIRForeignABILoweringSignature`].
pub type GenericLIRForeignABILoweringSignature = LIRForeignABILoweringSignature;
/// Backward-compatible name for [`LIRForeignABICompatibilitySignature`].
pub type GenericLIRForeignABICompatibilitySignature = LIRForeignABICompatibilitySignature;
/// Backward-compatible name for [`LIRForeignSymbolContract`].
pub type GenericLIRForeignSymbolContract = LIRForeignSymbolContract;
