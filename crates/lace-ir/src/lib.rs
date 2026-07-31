#![allow(
    clippy::upper_case_acronyms,
    reason = "LIR, HIR, and ID are repository-wide spellings for compiler acronyms."
)]

//! Lace-owned intermediate representations below checked HIR.
//!
//! [`GenericLIRProgram`] is the first backend-independent lowering boundary. It
//! owns every identity that survives semantic checking and preserves generic
//! wrappers, typed compile-time binders, specialization environments, protocol
//! evidence, nominal enum and struct definitions, and executable function
//! templates.
//! Nothing in the representation borrows semantic arenas or asks a later phase
//! to repeat name lookup, inference, overload resolution, or conformance
//! selection.
//! Function templates carry typed control-flow graphs whose stable block IDs,
//! block parameters, and branch arguments make SSA merging explicit without
//! giving presentation order or display names semantic meaning.
//! Before publishing that graph, lowering preserves selected-target evidence,
//! authenticated target declarations, and target-owned logical types and
//! values without choosing physical ABI layouts. Checked foreign declarations
//! likewise retain distinct Lace identity, source provenance, logical
//! signature, exact symbol contract, and both checked ABI views as inert
//! metadata. Direct calls and selected protocol-witness entries name foreign
//! declarations and authenticated compiler operations without turning either
//! into an ordinary function template; later specialization still decides
//! whether those callable kinds can enter a monomorphic program. The sealed
//! vocabulary admits distinct `C.Int`, `C.Size`, and `POSIX.SSize` logical
//! integers together with structurally distinct `C.RawPtr` and recursive
//! `C.Ptr<T>` values. The selected target description remains their sole ABI
//! authority; no logical type copies physical width, alignment, or LLVM state.
//! Neither boundary escapes a partial or silently incomplete program.
//!
//! Lowering is intentionally distinct from monomorphization. A generic body is
//! translated once under rigid binders; calls retain a template identity plus
//! the exact substitution environment at that occurrence. A later explicit
//! phase can therefore discover and materialize concrete instances without
//! rechecking source-level meaning. [`MonomorphicLIRProgram`] is the sealed
//! native boundary: its distinct runtime-only vocabulary makes residual
//! generic operations unrepresentable to backend clients.
//!

mod cfg_validation;
#[cfg(test)]
mod external_callable_test_support;
mod foreign_abi;
mod generic;
mod generic_cfg_builder;
#[cfg(any(test, feature = "cfg-test-support"))]
mod generic_cfg_test_support;
mod generic_dump;
mod generic_enums;
mod generic_lowering;
mod generic_lowering_error;
mod generic_structs;
mod generic_validation;
mod kernel_intrinsic;
#[cfg(test)]
mod kernel_intrinsic_test_support;
mod monomorphic;
mod monomorphic_dump;
mod monomorphization_error;
#[cfg(any(test, feature = "cfg-test-support"))]
mod semantic_test_support;
mod specialization_plan;
mod specialization_plan_dump;
mod type_specialization;
mod type_specialization_dump;

pub use foreign_abi::*;
pub use generic::*;
pub use generic_dump::dump_lir_program;
pub use generic_enums::*;
pub use generic_lowering::lower_checked_program;
pub use generic_lowering_error::GenericLIRLoweringError;
pub use generic_structs::*;
pub use kernel_intrinsic::*;
pub use monomorphic::*;
pub use monomorphic_dump::dump_monomorphic_lir;
pub use monomorphization_error::{MonomorphizationError, MonomorphizationPlanningError};
pub use specialization_plan::*;
pub use specialization_plan_dump::dump_monomorphization_plan;
pub use type_specialization_dump::dump_type_specialized_lir;

/// Sealed control-flow fixtures for black-box tests of downstream compiler phases.
#[cfg(feature = "cfg-test-support")]
pub mod cfg_test_support;
