//! Exact semantic contracts for irreducible compiler-kernel callables.
//!
//! Kernel declarations participate in ordinary semantic identity and call
//! checking, but their hidden names and signatures cannot be supplied by an
//! unrelated declaration-construction site. Each intrinsic identity owns one
//! program-independent contract over built-in type descriptors. A `TypeStore`
//! instantiates that descriptor only after a checked program owns the resulting
//! terms, preserving both one signature authority and owner-qualified types.
//!

use crate::{BuiltinType, CheckedTypeTerm, TypeStore};

const WIDEN_INT32_TO_INT_PARAMETERS: &[BuiltinType] = &[BuiltinType::Int32];
const INT32_BINARY_PARAMETERS: &[BuiltinType] = &[BuiltinType::Int32, BuiltinType::Int32];

/// Identifies one irreducible runtime operation exposed to embedded prelude source.
///
/// Kernel intrinsics are deliberately narrow. The prelude builds ordinary
/// language abstractions over them rather than asking later compiler phases to
/// recognize those abstractions by source spelling.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum KernelIntrinsic {
    /// Widens a fixed-width `Int32` value to the platform-default `Int` type.
    ///
    WidenInt32ToInt,
    /// Adds two `Int32` values and traps when their mathematical sum is out of range.
    CheckedAddInt32,
    /// Subtracts two `Int32` values and traps when their mathematical difference is out of range.
    CheckedSubtractInt32,
    /// Multiplies two `Int32` values and traps when their mathematical product is out of range.
    CheckedMultiplyInt32,
    /// Returns true exactly when the left `Int32` is less than the right one.
    ///
    /// Comparison uses signed mathematical ordering and cannot overflow.
    SignedLessThanInt32,
}

impl KernelIntrinsic {
    /// Exhaustively lists the provisional runtime-kernel callable inventory.
    ///
    pub const ALL: &'static [Self] = &[
        Self::WidenInt32ToInt,
        Self::CheckedAddInt32,
        Self::CheckedSubtractInt32,
        Self::CheckedMultiplyInt32,
        Self::SignedLessThanInt32,
    ];

    /// Returns the hidden declaration name visible only to embedded prelude source.
    ///
    pub const fn declaration_name(self) -> &'static str {
        match self {
            Self::WidenInt32ToInt => "__lace_widen_int32_to_int",
            Self::CheckedAddInt32 => "__lace_checked_add_int32",
            Self::CheckedSubtractInt32 => "__lace_checked_subtract_int32",
            Self::CheckedMultiplyInt32 => "__lace_checked_multiply_int32",
            Self::SignedLessThanInt32 => "__lace_signed_less_than_int32",
        }
    }

    /// Returns the program-independent callable signature owned by this identity.
    ///
    pub const fn signature(self) -> KernelIntrinsicSignature {
        match self {
            Self::WidenInt32ToInt => {
                KernelIntrinsicSignature::new(WIDEN_INT32_TO_INT_PARAMETERS, BuiltinType::Int)
            }
            Self::CheckedAddInt32 | Self::CheckedSubtractInt32 | Self::CheckedMultiplyInt32 => {
                KernelIntrinsicSignature::new(INT32_BINARY_PARAMETERS, BuiltinType::Int32)
            }
            Self::SignedLessThanInt32 => {
                KernelIntrinsicSignature::new(INT32_BINARY_PARAMETERS, BuiltinType::Bool)
            }
        }
    }
}

/// A kernel callable signature before its built-in types acquire a program owner.
///
/// This descriptor is the static authority suitable for auditing the kernel
/// inventory. It cannot contain `CheckedTypeTerm`, whose identity is meaningful
/// only within one `TypeStore`.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct KernelIntrinsicSignature {
    parameter_types: &'static [BuiltinType],
    return_type: BuiltinType,
}

impl KernelIntrinsicSignature {
    const fn new(parameter_types: &'static [BuiltinType], return_type: BuiltinType) -> Self {
        Self {
            parameter_types,
            return_type,
        }
    }

    /// Returns positional parameter types in call order.
    ///
    pub const fn parameter_types(self) -> &'static [BuiltinType] {
        self.parameter_types
    }

    /// Returns the built-in result type of the callable.
    ///
    pub const fn return_type(self) -> BuiltinType {
        self.return_type
    }
}

/// A kernel callable signature instantiated under one semantic-program owner.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedKernelIntrinsicSignature {
    parameter_types: Vec<CheckedTypeTerm>,
    return_type: CheckedTypeTerm,
}

impl CheckedKernelIntrinsicSignature {
    /// Returns owner-qualified positional parameter types in call order.
    ///
    pub fn parameter_types(&self) -> &[CheckedTypeTerm] {
        &self.parameter_types
    }

    /// Returns the owner-qualified result type of the callable.
    ///
    pub const fn return_type(&self) -> CheckedTypeTerm {
        self.return_type
    }
}

impl TypeStore {
    /// Instantiates a static kernel signature under this exact semantic owner.
    ///
    pub fn instantiate_kernel_intrinsic_signature(
        &self,
        signature: KernelIntrinsicSignature,
    ) -> CheckedKernelIntrinsicSignature {
        let checked_builtin = |type_| match type_ {
            BuiltinType::Type => self.type_classifier(),
            BuiltinType::Protocol => self.protocol_classifier(),
            BuiltinType::Unit => self.unit(),
            BuiltinType::Bool => self.bool_type(),
            BuiltinType::Int => self.int(),
            BuiltinType::Int32 => self.int32(),
        };

        CheckedKernelIntrinsicSignature {
            parameter_types: signature
                .parameter_types()
                .iter()
                .copied()
                .map(checked_builtin)
                .collect(),
            return_type: checked_builtin(signature.return_type()),
        }
    }
}
