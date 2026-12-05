//! Canonical compiler-kernel role and callable-contract vocabulary.
//!
//! Trusted source contributes declarations, but it does not define which
//! irreducible facilities the compiler understands. These exhaustive role
//! identities own accepted role names, required declaration names, and static
//! callable signatures before any semantic program exists. Structural
//! authentication and semantic bootstrap consume this vocabulary rather than
//! maintaining parallel name or signature tables.

use crate::{BuiltinType, CheckedTypeTerm, TypeStore};

/// Identifies one source-backed structural type family owned by the kernel.
///
/// Structural roles differ from primitive types: the declaration names a
/// compiler-recognized constructor family rather than one closed canonical
/// type. The role authenticates that exact declaration occurrence while the
/// semantic type store remains responsible for canonicalizing each application.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum KernelStructuralTypeRole {
    /// Lace's variable-arity structural tuple family.
    Tuple,
}

impl KernelStructuralTypeRole {
    /// Exhaustively lists structural roles in stable bootstrap order.
    pub const ALL: &'static [Self] = &[Self::Tuple];

    /// Returns the exact spelling accepted inside `kernel(role)`.
    pub const fn role_name(self) -> &'static str {
        match self {
            Self::Tuple => "tuple_type",
        }
    }

    /// Returns the exact source declaration name required for this role.
    pub const fn declaration_name(self) -> &'static str {
        match self {
            Self::Tuple => "Tuple",
        }
    }

    /// Returns this role's stable slot in complete bootstrap registries.
    pub(super) const fn ordinal(self) -> usize {
        match self {
            Self::Tuple => 0,
        }
    }

    pub(super) fn from_role_name(name: &str) -> Option<Self> {
        Self::ALL
            .iter()
            .copied()
            .find(|role| role.role_name() == name)
    }
}

/// Identifies one named primitive type role required from compiler-kernel source.
///
/// A role owns both accepted source spellings: the spelling inside
/// `kernel(role)` and the declaration name following `type`. It also owns the
/// built-in descriptor whose canonical program-local term the declaration
/// denotes. Keeping these facts together prevents bootstrap validation and
/// declaration construction from drifting into separate role tables.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum KernelPrimitiveTypeRole {
    /// The classifier inhabited by ordinary type values.
    Type,
    /// The unique no-information value type.
    Unit,
    /// The two-valued truth type.
    Bool,
    /// The platform-default signed integer type.
    Int,
    /// The fixed-width signed 32-bit integer type.
    Int32,
}

impl KernelPrimitiveTypeRole {
    /// Exhaustively lists primitive roles in stable bootstrap order.
    pub const ALL: &'static [Self] = &[Self::Type, Self::Unit, Self::Bool, Self::Int, Self::Int32];

    /// Returns the exact spelling accepted inside `kernel(role)`.
    pub const fn role_name(self) -> &'static str {
        match self {
            Self::Type => "type_type",
            Self::Unit => "unit_type",
            Self::Bool => "bool_type",
            Self::Int => "int_type",
            Self::Int32 => "int32_type",
        }
    }

    /// Returns the exact source declaration name required for this role.
    pub const fn declaration_name(self) -> &'static str {
        match self {
            Self::Type => "Type",
            Self::Unit => "Unit",
            Self::Bool => "Bool",
            Self::Int => "Int",
            Self::Int32 => "Int32",
        }
    }

    /// Returns the compiler-owned primitive descriptor denoted by this role.
    pub const fn builtin_type(self) -> BuiltinType {
        match self {
            Self::Type => BuiltinType::Type,
            Self::Unit => BuiltinType::Unit,
            Self::Bool => BuiltinType::Bool,
            Self::Int => BuiltinType::Int,
            Self::Int32 => BuiltinType::Int32,
        }
    }

    /// Returns this role's stable slot in complete bootstrap registries.
    pub(super) const fn ordinal(self) -> usize {
        match self {
            Self::Type => 0,
            Self::Unit => 1,
            Self::Bool => 2,
            Self::Int => 3,
            Self::Int32 => 4,
        }
    }

    pub(super) fn from_role_name(name: &str) -> Option<Self> {
        Self::ALL
            .iter()
            .copied()
            .find(|role| role.role_name() == name)
    }

    /// Resolves this role's descriptor to one program's canonical checked term.
    pub(crate) fn checked_type(self, types: &TypeStore) -> CheckedTypeTerm {
        types.checked_builtin_type(self.builtin_type())
    }
}

const WIDEN_INT32_TO_INT_PARAMETERS: &[KernelIntrinsicParameterContract] =
    &[KernelIntrinsicParameterContract::unlabeled(
        KernelPrimitiveTypeRole::Int32,
    )];
const INT32_BINARY_PARAMETERS: &[KernelIntrinsicParameterContract] = &[
    KernelIntrinsicParameterContract::unlabeled(KernelPrimitiveTypeRole::Int32),
    KernelIntrinsicParameterContract::unlabeled(KernelPrimitiveTypeRole::Int32),
];
const INT_BINARY_PARAMETERS: &[KernelIntrinsicParameterContract] = &[
    KernelIntrinsicParameterContract::unlabeled(KernelPrimitiveTypeRole::Int),
    KernelIntrinsicParameterContract::unlabeled(KernelPrimitiveTypeRole::Int),
];
const NO_PARAMETERS: &[KernelIntrinsicParameterContract] = &[];

/// Identifies one irreducible callable exposed to embedded prelude source.
///
/// Kernel intrinsics are deliberately narrow. The prelude builds ordinary
/// language abstractions over them rather than asking later compiler phases to
/// recognize those abstractions by source spelling.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum KernelIntrinsic {
    /// Widens a fixed-width `Int32` value to the platform-default `Int` type.
    WidenInt32ToInt,
    /// Adds two `Int32` values and traps when their mathematical sum is out of range.
    CheckedAddInt32,
    /// Subtracts two `Int32` values and traps when their mathematical difference is out of range.
    CheckedSubtractInt32,
    /// Multiplies two `Int32` values and traps when their mathematical product is out of range.
    CheckedMultiplyInt32,
    /// Divides two `Int32` values toward zero.
    ///
    /// A zero divisor or the minimum-value/-1 overflow pair traps.
    CheckedDivideInt32,
    /// Computes signed `Int32` remainder with the dividend's sign.
    ///
    /// A zero divisor or the minimum-value/-1 overflow pair traps.
    CheckedRemainderInt32,
    /// Returns true exactly when the left `Int32` is less than the right one.
    ///
    /// Comparison uses signed mathematical ordering and cannot overflow.
    SignedLessThanInt32,
    /// Adds two target-selected `Int` values and traps on signed overflow.
    CheckedAddInt,
    /// Subtracts two target-selected `Int` values and traps on signed overflow.
    CheckedSubtractInt,
    /// Returns true exactly when the left `Int` is less than the right one.
    ///
    /// Comparison uses signed mathematical ordering at the selected target's
    /// ordinary Lace integer width and cannot overflow.
    SignedLessThanInt,
    /// Terminates the current execution immediately without returning.
    ///
    /// The callable's source-level result is `Unit`; noncontinuation is an
    /// independent effect authenticated by this exact kernel identity.
    Trap,
    /// Multiplies two target-selected `Int` values and traps on signed overflow.
    CheckedMultiplyInt,
}

impl KernelIntrinsic {
    /// Exhaustively lists the current compiler-kernel callable inventory.
    pub const ALL: &'static [Self] = &[
        Self::WidenInt32ToInt,
        Self::CheckedAddInt32,
        Self::CheckedSubtractInt32,
        Self::CheckedMultiplyInt32,
        Self::CheckedDivideInt32,
        Self::CheckedRemainderInt32,
        Self::SignedLessThanInt32,
        Self::CheckedAddInt,
        Self::CheckedSubtractInt,
        Self::SignedLessThanInt,
        Self::Trap,
        Self::CheckedMultiplyInt,
    ];

    /// Returns the exact spelling accepted inside `kernel(role)`.
    pub const fn role_name(self) -> &'static str {
        match self {
            Self::WidenInt32ToInt => "widen_int32_to_int",
            Self::CheckedAddInt32 => "checked_add_int32",
            Self::CheckedSubtractInt32 => "checked_subtract_int32",
            Self::CheckedMultiplyInt32 => "checked_multiply_int32",
            Self::CheckedDivideInt32 => "checked_divide_int32",
            Self::CheckedRemainderInt32 => "checked_remainder_int32",
            Self::SignedLessThanInt32 => "signed_less_than_int32",
            Self::CheckedAddInt => "checked_add_int",
            Self::CheckedSubtractInt => "checked_subtract_int",
            Self::SignedLessThanInt => "signed_less_than_int",
            Self::Trap => "trap",
            Self::CheckedMultiplyInt => "checked_multiply_int",
        }
    }

    /// Returns the hidden declaration name visible only to embedded prelude source.
    pub const fn declaration_name(self) -> &'static str {
        match self {
            Self::WidenInt32ToInt => "__lace_widen_int32_to_int",
            Self::CheckedAddInt32 => "__lace_checked_add_int32",
            Self::CheckedSubtractInt32 => "__lace_checked_subtract_int32",
            Self::CheckedMultiplyInt32 => "__lace_checked_multiply_int32",
            Self::CheckedDivideInt32 => "__lace_checked_divide_int32",
            Self::CheckedRemainderInt32 => "__lace_checked_remainder_int32",
            Self::SignedLessThanInt32 => "__lace_signed_less_than_int32",
            Self::CheckedAddInt => "__lace_checked_add_int",
            Self::CheckedSubtractInt => "__lace_checked_subtract_int",
            Self::SignedLessThanInt => "__lace_signed_less_than_int",
            Self::Trap => "__lace_trap",
            Self::CheckedMultiplyInt => "__lace_checked_multiply_int",
        }
    }

    /// Returns the program-independent callable signature owned by this identity.
    pub const fn signature(self) -> KernelIntrinsicSignature {
        match self {
            Self::WidenInt32ToInt => KernelIntrinsicSignature::new(
                WIDEN_INT32_TO_INT_PARAMETERS,
                KernelPrimitiveTypeRole::Int,
            ),
            Self::CheckedAddInt32
            | Self::CheckedSubtractInt32
            | Self::CheckedMultiplyInt32
            | Self::CheckedDivideInt32
            | Self::CheckedRemainderInt32 => KernelIntrinsicSignature::new(
                INT32_BINARY_PARAMETERS,
                KernelPrimitiveTypeRole::Int32,
            ),
            Self::SignedLessThanInt32 => KernelIntrinsicSignature::new(
                INT32_BINARY_PARAMETERS,
                KernelPrimitiveTypeRole::Bool,
            ),
            Self::CheckedAddInt | Self::CheckedSubtractInt | Self::CheckedMultiplyInt => {
                KernelIntrinsicSignature::new(INT_BINARY_PARAMETERS, KernelPrimitiveTypeRole::Int)
            }
            Self::SignedLessThanInt => {
                KernelIntrinsicSignature::new(INT_BINARY_PARAMETERS, KernelPrimitiveTypeRole::Bool)
            }
            Self::Trap => {
                KernelIntrinsicSignature::new(NO_PARAMETERS, KernelPrimitiveTypeRole::Unit)
            }
        }
    }

    /// Returns this identity's stable slot in complete bootstrap registries.
    ///
    /// A slot is a storage position and grants no authority. Slots must form
    /// a dense permutation of `0..ALL.len()`; a new identity is appended to
    /// `ALL` with the next slot, so existing slots never move.
    pub(super) const fn ordinal(self) -> usize {
        match self {
            Self::WidenInt32ToInt => 0,
            Self::CheckedAddInt32 => 1,
            Self::CheckedSubtractInt32 => 2,
            Self::CheckedMultiplyInt32 => 3,
            Self::CheckedDivideInt32 => 4,
            Self::CheckedRemainderInt32 => 5,
            Self::SignedLessThanInt32 => 6,
            Self::CheckedAddInt => 7,
            Self::CheckedSubtractInt => 8,
            Self::SignedLessThanInt => 9,
            Self::Trap => 10,
            Self::CheckedMultiplyInt => 11,
        }
    }

    pub(super) fn from_role_name(name: &str) -> Option<Self> {
        Self::ALL
            .iter()
            .copied()
            .find(|intrinsic| intrinsic.role_name() == name)
    }
}

/// One identity-owned parameter slot in a static intrinsic contract.
///
/// External labels participate in callable identity. The type role names one
/// required source-backed primitive rather than duplicating its source spelling
/// or accepting an arbitrary built-in descriptor with no kernel declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct KernelIntrinsicParameterContract {
    external_label: Option<&'static str>,
    type_role: KernelPrimitiveTypeRole,
}

impl KernelIntrinsicParameterContract {
    const fn unlabeled(type_role: KernelPrimitiveTypeRole) -> Self {
        Self {
            external_label: None,
            type_role,
        }
    }

    /// Returns the exact external label required at this parameter slot.
    pub const fn external_label(self) -> Option<&'static str> {
        self.external_label
    }

    /// Returns the source-backed primitive role required at this slot.
    pub const fn type_role(self) -> KernelPrimitiveTypeRole {
        self.type_role
    }
}

/// A kernel callable signature before primitive roles acquire a program owner.
///
/// This descriptor is the static authority suitable for auditing the kernel
/// inventory. It cannot contain `CheckedTypeTerm`, whose identity is meaningful
/// only within one `TypeStore`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct KernelIntrinsicSignature {
    parameters: &'static [KernelIntrinsicParameterContract],
    return_type_role: KernelPrimitiveTypeRole,
}

impl KernelIntrinsicSignature {
    const fn new(
        parameters: &'static [KernelIntrinsicParameterContract],
        return_type_role: KernelPrimitiveTypeRole,
    ) -> Self {
        Self {
            parameters,
            return_type_role,
        }
    }

    /// Returns ordered label-and-type contracts in declaration order.
    pub const fn parameters(self) -> &'static [KernelIntrinsicParameterContract] {
        self.parameters
    }

    /// Returns the source-backed primitive role required for the result.
    pub const fn return_type_role(self) -> KernelPrimitiveTypeRole {
        self.return_type_role
    }
}
