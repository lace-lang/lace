//! Cross-phase call contracts for irreducible compiler-kernel operations.
//!
//! A generic kernel identity owns one exact signature over the LIR vocabulary.
//! The monomorphic identity is an exhaustive projection of that same identity,
//! so it delegates contract and stable-name queries rather than maintaining a
//! second table. Runtime readiness asks whether every contract type has a
//! sealed monomorphic representation. `Unit` does, even though the later LLVM
//! boundary erases its direct values instead of materializing LLVM SSA.
//!

use crate::{
    GenericLIRBuiltinType, GenericLIRKernelIntrinsic, MonomorphicLIRKernelIntrinsic,
    MonomorphicLIRType,
};

const WIDEN_INT32_TO_INT_PARAMETERS: &[LIRKernelValueType] = &[LIRKernelValueType::Int32];
const INT32_BINARY_PARAMETERS: &[LIRKernelValueType] =
    &[LIRKernelValueType::Int32, LIRKernelValueType::Int32];
const INT_BINARY_PARAMETERS: &[LIRKernelValueType] =
    &[LIRKernelValueType::Int, LIRKernelValueType::Int];

/// A built-in runtime type appearing in a kernel callable's LIR contract.
///
/// This inventory is independent of [`crate::MonomorphicLIRType`] so generic
/// contracts remain the source of truth while readiness checks project them
/// exhaustively into the sealed runtime vocabulary.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LIRKernelValueType {
    /// The singleton type whose direct runtime traffic erases at LLVM lowering.
    Unit,
    /// The built-in Boolean type.
    Bool,
    /// The platform-default integer type.
    Int,
    /// The signed, two's-complement 32-bit integer type.
    Int32,
}

impl LIRKernelValueType {
    /// Projects this contract type into the generic LIR built-in vocabulary.
    ///
    pub(crate) const fn generic_lir_builtin_type(self) -> GenericLIRBuiltinType {
        match self {
            Self::Unit => GenericLIRBuiltinType::Unit,
            Self::Bool => GenericLIRBuiltinType::Bool,
            Self::Int => GenericLIRBuiltinType::Int,
            Self::Int32 => GenericLIRBuiltinType::Int32,
        }
    }

    /// Projects a representable contract type into sealed monomorphic LIR.
    ///
    /// `Unit` remains a semantic monomorphic type here and is erased only by
    /// the later LLVM direct-value boundary. `Int` retains its distinct logical
    /// identity; its target-selected layout is resolved only by native lowering.
    ///
    pub(crate) const fn monomorphic_lir_type(self) -> Option<MonomorphicLIRType> {
        match self {
            Self::Unit => Some(MonomorphicLIRType::Unit),
            Self::Bool => Some(MonomorphicLIRType::Bool),
            Self::Int => Some(MonomorphicLIRType::Int),
            Self::Int32 => Some(MonomorphicLIRType::Int32),
        }
    }

    /// Returns a stable spelling for diagnostics and serialized presentations.
    ///
    pub const fn stable_code(self) -> &'static str {
        match self {
            Self::Unit => "Unit",
            Self::Bool => "Bool",
            Self::Int => "Int",
            Self::Int32 => "Int32",
        }
    }
}

/// The complete positional signature of one generic LIR kernel callable.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LIRKernelCallContract {
    parameter_types: &'static [LIRKernelValueType],
    result_type: LIRKernelValueType,
}

impl LIRKernelCallContract {
    /// Constructs a static kernel-call signature.
    ///
    pub const fn new(
        parameter_types: &'static [LIRKernelValueType],
        result_type: LIRKernelValueType,
    ) -> Self {
        Self {
            parameter_types,
            result_type,
        }
    }

    /// Returns positional parameter types in call order.
    ///
    pub const fn parameter_types(self) -> &'static [LIRKernelValueType] {
        self.parameter_types
    }

    /// Returns the callable's result type.
    ///
    pub const fn result_type(self) -> LIRKernelValueType {
        self.result_type
    }

    /// Classifies whether this signature can enter sealed monomorphic LIR.
    ///
    pub fn runtime_readiness(self) -> LIRKernelRuntimeReadiness {
        for (parameter_index, type_) in self.parameter_types.iter().copied().enumerate() {
            if type_.monomorphic_lir_type().is_none() {
                return LIRKernelRuntimeReadiness::UnsupportedParameterType {
                    parameter_index,
                    type_,
                };
            }
        }

        if self.result_type.monomorphic_lir_type().is_none() {
            return LIRKernelRuntimeReadiness::UnsupportedResultType {
                type_: self.result_type,
            };
        }

        LIRKernelRuntimeReadiness::Executable
    }
}

/// Why a truthful kernel signature can or cannot execute in native LIR today.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LIRKernelRuntimeReadiness {
    /// Every signature type has a sealed monomorphic LIR representation.
    Executable,
    /// One positional parameter uses a type outside the sealed runtime subset.
    UnsupportedParameterType {
        /// The zero-based position of the first unsupported parameter.
        parameter_index: usize,
        /// The runtime type that prevents execution.
        type_: LIRKernelValueType,
    },
    /// The result uses a type outside the sealed runtime subset.
    UnsupportedResultType {
        /// The runtime type that prevents execution.
        type_: LIRKernelValueType,
    },
}

impl GenericLIRKernelIntrinsic {
    /// Returns the one authoritative LIR call contract for this identity.
    ///
    pub const fn call_contract(self) -> LIRKernelCallContract {
        match self {
            Self::WidenInt32ToInt => {
                LIRKernelCallContract::new(WIDEN_INT32_TO_INT_PARAMETERS, LIRKernelValueType::Int)
            }
            Self::CheckedAddInt32
            | Self::CheckedSubtractInt32
            | Self::CheckedMultiplyInt32
            | Self::CheckedDivideInt32
            | Self::CheckedRemainderInt32 => {
                LIRKernelCallContract::new(INT32_BINARY_PARAMETERS, LIRKernelValueType::Int32)
            }
            Self::SignedLessThanInt32 => {
                LIRKernelCallContract::new(INT32_BINARY_PARAMETERS, LIRKernelValueType::Bool)
            }
            Self::CheckedAddInt | Self::CheckedSubtractInt | Self::CheckedMultiplyInt => {
                LIRKernelCallContract::new(INT_BINARY_PARAMETERS, LIRKernelValueType::Int)
            }
            Self::SignedLessThanInt => {
                LIRKernelCallContract::new(INT_BINARY_PARAMETERS, LIRKernelValueType::Bool)
            }
            Self::Trap => LIRKernelCallContract::new(&[], LIRKernelValueType::Unit),
        }
    }

    /// Classifies this intrinsic against the sealed monomorphic type subset.
    ///
    pub fn runtime_readiness(self) -> LIRKernelRuntimeReadiness {
        self.call_contract().runtime_readiness()
    }

    /// Returns a stable, presentation-independent code for dumps and diagnostics.
    ///
    pub const fn stable_code(self) -> &'static str {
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
}

impl MonomorphicLIRKernelIntrinsic {
    /// Projects an exact generic LIR identity into its monomorphic counterpart.
    ///
    pub const fn from_generic_lir(intrinsic: GenericLIRKernelIntrinsic) -> Self {
        match intrinsic {
            GenericLIRKernelIntrinsic::WidenInt32ToInt => Self::WidenInt32ToInt,
            GenericLIRKernelIntrinsic::CheckedAddInt32 => Self::CheckedAddInt32,
            GenericLIRKernelIntrinsic::CheckedSubtractInt32 => Self::CheckedSubtractInt32,
            GenericLIRKernelIntrinsic::CheckedMultiplyInt32 => Self::CheckedMultiplyInt32,
            GenericLIRKernelIntrinsic::CheckedDivideInt32 => Self::CheckedDivideInt32,
            GenericLIRKernelIntrinsic::CheckedRemainderInt32 => Self::CheckedRemainderInt32,
            GenericLIRKernelIntrinsic::SignedLessThanInt32 => Self::SignedLessThanInt32,
            GenericLIRKernelIntrinsic::CheckedAddInt => Self::CheckedAddInt,
            GenericLIRKernelIntrinsic::CheckedSubtractInt => Self::CheckedSubtractInt,
            GenericLIRKernelIntrinsic::SignedLessThanInt => Self::SignedLessThanInt,
            GenericLIRKernelIntrinsic::Trap => Self::Trap,
            GenericLIRKernelIntrinsic::CheckedMultiplyInt => Self::CheckedMultiplyInt,
        }
    }

    /// Returns the exact generic identity from which this identity was projected.
    ///
    pub const fn generic_lir_identity(self) -> GenericLIRKernelIntrinsic {
        match self {
            Self::WidenInt32ToInt => GenericLIRKernelIntrinsic::WidenInt32ToInt,
            Self::CheckedAddInt32 => GenericLIRKernelIntrinsic::CheckedAddInt32,
            Self::CheckedSubtractInt32 => GenericLIRKernelIntrinsic::CheckedSubtractInt32,
            Self::CheckedMultiplyInt32 => GenericLIRKernelIntrinsic::CheckedMultiplyInt32,
            Self::CheckedDivideInt32 => GenericLIRKernelIntrinsic::CheckedDivideInt32,
            Self::CheckedRemainderInt32 => GenericLIRKernelIntrinsic::CheckedRemainderInt32,
            Self::SignedLessThanInt32 => GenericLIRKernelIntrinsic::SignedLessThanInt32,
            Self::CheckedAddInt => GenericLIRKernelIntrinsic::CheckedAddInt,
            Self::CheckedSubtractInt => GenericLIRKernelIntrinsic::CheckedSubtractInt,
            Self::SignedLessThanInt => GenericLIRKernelIntrinsic::SignedLessThanInt,
            Self::Trap => GenericLIRKernelIntrinsic::Trap,
            Self::CheckedMultiplyInt => GenericLIRKernelIntrinsic::CheckedMultiplyInt,
        }
    }

    /// Returns the authoritative generic LIR call contract.
    ///
    pub const fn call_contract(self) -> LIRKernelCallContract {
        self.generic_lir_identity().call_contract()
    }

    /// Classifies this intrinsic against the sealed monomorphic type subset.
    ///
    pub fn runtime_readiness(self) -> LIRKernelRuntimeReadiness {
        self.call_contract().runtime_readiness()
    }

    /// Returns the same stable code used by the generic identity.
    ///
    pub const fn stable_code(self) -> &'static str {
        self.generic_lir_identity().stable_code()
    }
}
