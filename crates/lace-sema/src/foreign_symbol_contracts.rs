//! Artifact-wide compatibility checking for checked foreign symbol contracts.
//!
//! # Problem
//!
//! A foreign declaration is checked inside one logical module, but its external
//! symbol belongs to the native artifact assembled from every admitted module.
//! Ordinary visibility therefore cannot decide whether two declarations of the
//! same exact symbol are compatible. Waiting until LLVM declaration emission
//! would make a source-level contract depend on reachability and backend order.
//!
//! # Challenges
//!
//! Symbol identity is byte-oriented, while diagnostics must be deterministic
//! and reader-safe. Compatibility also concerns only checked target ABI facts:
//! logical labels, parameter names, `Unit`-erased positions, and semantic type
//! identities must not leak back into the comparison. Finally, the current
//! semantic request contributes one checked program, but the validation service
//! must compose when a future artifact contains several independently checked
//! inputs.
//!
//! # Approach
//!
//! A **checked foreign symbol contract occurrence** projects exactly the
//! already-validated linkage and ordinal-free ABI evidence needed by this pass,
//! together with source origin. Clients supply occurrences in artifact order;
//! [`validate_foreign_symbol_contracts`] preserves that order, keys lookup by
//! exact decoded bytes, and compares every later occurrence with the first
//! occurrence for its symbol. Structured conflicts retain an explicitly ordered
//! list of differences so semantic checking and future artifact assembly can
//! share the judgment without sharing diagnostic policy.

use std::collections::HashMap;
use std::fmt;

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_target::{ForeignCallingConvention, IntegerSignedness, TargetDescription};

use crate::{
    CheckedForeignFunction, CheckedModuleInventory, ForeignABICompatibilitySignature,
    ForeignABIResult, ForeignABIValueType, ForeignFunctionID, ForeignSymbolName, ModuleID,
    SemanticProgramID,
};

/// Source and semantic ownership of one checked foreign symbol occurrence.
///
/// Ownership is evidence and diagnostic provenance, not part of external
/// symbol identity or ABI compatibility.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ForeignSymbolContractOrigin {
    program: SemanticProgramID,
    module: ModuleID,
    foreign_function: ForeignFunctionID,
    declaration_span: Span,
    symbol_span: Span,
}

impl ForeignSymbolContractOrigin {
    /// Returns the semantic-program revision that admitted this declaration.
    pub fn program(self) -> SemanticProgramID {
        self.program
    }

    /// Returns the admitted logical module containing this declaration.
    pub fn module(self) -> ModuleID {
        self.module
    }

    /// Returns the checked foreign-function identity.
    pub fn foreign_function(self) -> ForeignFunctionID {
        self.foreign_function
    }

    /// Returns the complete foreign declaration source extent.
    pub fn declaration_span(self) -> Span {
        self.declaration_span
    }

    /// Returns the source literal that supplied the external symbol.
    pub fn symbol_span(self) -> Span {
        self.symbol_span
    }
}

/// One admitted declaration's complete artifact-level symbol contract.
///
/// Values borrow immutable checked evidence. Construction follows checked
/// module inventory rather than source visibility, imports, or reachability.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckedForeignSymbolContractOccurrence<'checked> {
    symbol: &'checked ForeignSymbolName,
    target_description: TargetDescription,
    calling_convention: ForeignCallingConvention,
    abi_compatibility_signature: &'checked ForeignABICompatibilitySignature,
    origin: ForeignSymbolContractOrigin,
}

impl<'checked> CheckedForeignSymbolContractOccurrence<'checked> {
    /// Projects an admitted declaration without reopening any ABI judgment.
    fn from_checked(
        program: SemanticProgramID,
        declaration: &'checked CheckedForeignFunction,
    ) -> Self {
        assert!(
            declaration.id().belongs_to_program(program),
            "a symbol-contract occurrence must retain its checked-program owner",
        );
        assert!(
            declaration.module().belongs_to(program),
            "a symbol-contract occurrence's module must share its checked-program owner",
        );

        let linkage = declaration.linkage();
        Self {
            symbol: linkage.symbol(),
            target_description: linkage.target_description(),
            calling_convention: linkage.calling_convention(),
            abi_compatibility_signature: declaration.abi_compatibility_signature(),
            origin: ForeignSymbolContractOrigin {
                program,
                module: declaration.module(),
                foreign_function: declaration.id(),
                declaration_span: declaration.declaration_span(),
                symbol_span: linkage.symbol_span(),
            },
        }
    }

    /// Returns the exact decoded external symbol bytes and display adapter.
    pub fn symbol(self) -> &'checked ForeignSymbolName {
        self.symbol
    }

    /// Returns the selected target ABI evidence attached during admission.
    pub fn target_description(self) -> TargetDescription {
        self.target_description
    }

    /// Returns the target-supported foreign calling convention.
    pub fn calling_convention(self) -> ForeignCallingConvention {
        self.calling_convention
    }

    /// Returns the ordinal-free ABI compatibility signature.
    pub fn abi_compatibility_signature(self) -> &'checked ForeignABICompatibilitySignature {
        self.abi_compatibility_signature
    }

    /// Returns semantic and source provenance for this occurrence.
    pub fn origin(self) -> ForeignSymbolContractOrigin {
        self.origin
    }
}

/// One ordered ABI fact that disagrees between same-symbol declarations.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ForeignSymbolContractDifference {
    /// The declarations were admitted against different selected target ABIs.
    SelectedTargetABI {
        /// Target ABI attached to the first occurrence.
        first: TargetDescription,
        /// Target ABI attached to the later conflicting occurrence.
        conflicting: TargetDescription,
    },
    /// The declarations select different foreign calling conventions.
    CallingConvention {
        /// Calling convention attached to the first occurrence.
        first: ForeignCallingConvention,
        /// Calling convention attached to the later conflicting occurrence.
        conflicting: ForeignCallingConvention,
    },
    /// The declarations produce different normalized ABI results.
    Result {
        /// Result attached to the first occurrence.
        first: ForeignABIResult,
        /// Result attached to the later conflicting occurrence.
        conflicting: ForeignABIResult,
    },
    /// The declarations materialize different numbers of ABI parameters.
    ParameterCount {
        /// Materialized parameter count of the first occurrence.
        first: usize,
        /// Materialized parameter count of the later conflicting occurrence.
        conflicting: usize,
    },
    /// One shared materialized ABI parameter slot has different types.
    ParameterType {
        /// One-based ABI slot number, independent of logical source ordinals.
        abi_slot: usize,
        /// ABI type attached to the first occurrence.
        first: ForeignABIValueType,
        /// ABI type attached to the later conflicting occurrence.
        conflicting: ForeignABIValueType,
    },
}

/// One later declaration that disagrees with its symbol's first occurrence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ForeignSymbolContractConflict<'checked> {
    first: CheckedForeignSymbolContractOccurrence<'checked>,
    conflicting: CheckedForeignSymbolContractOccurrence<'checked>,
    differences: Box<[ForeignSymbolContractDifference]>,
}

impl<'checked> ForeignSymbolContractConflict<'checked> {
    /// Returns the deterministic first occurrence used as the comparison anchor.
    pub fn first(&self) -> CheckedForeignSymbolContractOccurrence<'checked> {
        self.first
    }

    /// Returns the later incompatible occurrence diagnosed by this conflict.
    pub fn conflicting(&self) -> CheckedForeignSymbolContractOccurrence<'checked> {
        self.conflicting
    }

    /// Returns every disagreement in stable diagnostic order.
    pub fn differences(&self) -> &[ForeignSymbolContractDifference] {
        &self.differences
    }
}

/// Nonempty ordered conflicts found in one artifact-level occurrence sequence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ForeignSymbolContractConflicts<'checked> {
    conflicts: Box<[ForeignSymbolContractConflict<'checked>]>,
}

impl<'checked> ForeignSymbolContractConflicts<'checked> {
    /// Returns one conflict for each later occurrence incompatible with its anchor.
    pub fn conflicts(&self) -> &[ForeignSymbolContractConflict<'checked>] {
        &self.conflicts
    }
}

/// Validates an explicitly ordered artifact sequence of checked occurrences.
///
/// Equal exact symbol bytes select one contract group. The first occurrence in
/// the supplied sequence remains that group's comparison anchor, and each later
/// incompatible occurrence contributes one ordered structured conflict.
pub fn validate_foreign_symbol_contracts<'checked>(
    occurrences: impl IntoIterator<Item = CheckedForeignSymbolContractOccurrence<'checked>>,
) -> Result<(), ForeignSymbolContractConflicts<'checked>> {
    // The hash index answers only where a symbol's anchor is. Walking the
    // supplied sequence, rather than this map, determines every result order.
    // Borrowed byte slices compare and hash by content, so distinct checked
    // programs with equal decoded symbol bytes join the same group.
    let mut first_by_exact_symbol =
        HashMap::<&'checked [u8], CheckedForeignSymbolContractOccurrence<'checked>>::new();
    let mut conflicts = Vec::new();

    for occurrence in occurrences {
        let exact_symbol = occurrence.symbol().as_bytes();
        let Some(first) = first_by_exact_symbol.get(exact_symbol).copied() else {
            first_by_exact_symbol.insert(exact_symbol, occurrence);
            continue;
        };

        let differences = foreign_symbol_contract_differences(first, occurrence);
        if differences.is_empty() {
            continue;
        }
        conflicts.push(ForeignSymbolContractConflict {
            first,
            conflicting: occurrence,
            differences: differences.into_boxed_slice(),
        });
    }

    if conflicts.is_empty() {
        Ok(())
    } else {
        Err(ForeignSymbolContractConflicts {
            conflicts: conflicts.into_boxed_slice(),
        })
    }
}

/// Compares only the checked artifact-level axes in diagnostic order.
fn foreign_symbol_contract_differences(
    first: CheckedForeignSymbolContractOccurrence<'_>,
    conflicting: CheckedForeignSymbolContractOccurrence<'_>,
) -> Vec<ForeignSymbolContractDifference> {
    let mut differences = Vec::new();

    append_difference_if_values_disagree(
        &mut differences,
        first.target_description(),
        conflicting.target_description(),
        |first, conflicting| ForeignSymbolContractDifference::SelectedTargetABI {
            first,
            conflicting,
        },
    );
    append_difference_if_values_disagree(
        &mut differences,
        first.calling_convention(),
        conflicting.calling_convention(),
        |first, conflicting| ForeignSymbolContractDifference::CallingConvention {
            first,
            conflicting,
        },
    );

    let first_signature = first.abi_compatibility_signature();
    let conflicting_signature = conflicting.abi_compatibility_signature();
    append_difference_if_values_disagree(
        &mut differences,
        first_signature.result(),
        conflicting_signature.result(),
        |first, conflicting| ForeignSymbolContractDifference::Result { first, conflicting },
    );

    let first_parameters = first_signature.parameter_types();
    let conflicting_parameters = conflicting_signature.parameter_types();
    append_difference_if_values_disagree(
        &mut differences,
        first_parameters.len(),
        conflicting_parameters.len(),
        |first, conflicting| ForeignSymbolContractDifference::ParameterCount { first, conflicting },
    );
    for (zero_based_slot, (first_type, conflicting_type)) in first_parameters
        .iter()
        .zip(conflicting_parameters)
        .enumerate()
    {
        append_difference_if_values_disagree(
            &mut differences,
            *first_type,
            *conflicting_type,
            |first, conflicting| ForeignSymbolContractDifference::ParameterType {
                abi_slot: zero_based_slot + 1,
                first,
                conflicting,
            },
        );
    }

    differences
}

/// Appends one axis-specific difference exactly when its checked facts disagree.
fn append_difference_if_values_disagree<Value: Copy + Eq>(
    differences: &mut Vec<ForeignSymbolContractDifference>,
    first: Value,
    conflicting: Value,
    difference: impl FnOnce(Value, Value) -> ForeignSymbolContractDifference,
) {
    if first != conflicting {
        differences.push(difference(first, conflicting));
    }
}

/// Iterates the admitted checked inventory in artifact-contract order.
///
/// Dense module-inventory order is followed by each HIR module's kind-local
/// foreign declaration order. A missing HIR owner, such as the kernel, yields
/// no occurrences. Unactivated catalog modules are absent from the checked
/// inventory and therefore cannot contribute.
pub(crate) fn ordered_foreign_symbol_contract_occurrences(
    module_inventory: &CheckedModuleInventory,
) -> impl Iterator<Item = CheckedForeignSymbolContractOccurrence<'_>> {
    let program = module_inventory.program();
    module_inventory.iter().flat_map(move |module| {
        module.hir().into_iter().flat_map(move |hir| {
            hir.foreign_functions().iter().map(move |foreign| {
                CheckedForeignSymbolContractOccurrence::from_checked(
                    program,
                    foreign.checked_declaration(),
                )
            })
        })
    })
}

/// Converts structured contract conflicts into deterministic source diagnostics.
pub(crate) fn foreign_symbol_contract_diagnostics(
    conflicts: &ForeignSymbolContractConflicts<'_>,
) -> Vec<Diagnostic> {
    conflicts
        .conflicts()
        .iter()
        .map(|conflict| {
            let first = conflict.first();
            let conflicting = conflict.conflicting();
            let mut diagnostic = Diagnostic::new(
                Severity::Error,
                format!(
                    "incompatible foreign declarations for symbol `{}`",
                    conflicting.symbol(),
                ),
                Label::new(
                    conflicting.origin().symbol_span(),
                    "this later declaration has an incompatible symbol contract",
                ),
            )
            .with_secondary_label(Label::new(
                first.origin().symbol_span(),
                "the first declaration of this exact symbol is here",
            ));

            for difference in conflict.differences() {
                diagnostic =
                    diagnostic.with_note(foreign_symbol_contract_difference_note(*difference));
            }
            diagnostic
        })
        .collect()
}

/// Describes both sides of one structured difference without losing its order.
fn foreign_symbol_contract_difference_note(difference: ForeignSymbolContractDifference) -> String {
    match difference {
        ForeignSymbolContractDifference::SelectedTargetABI { first, conflicting } => format!(
            "selected target ABI differs: first `{}`, conflicting `{}`",
            TargetDescriptionDisplay(first),
            TargetDescriptionDisplay(conflicting),
        ),
        ForeignSymbolContractDifference::CallingConvention { first, conflicting } => format!(
            "calling convention differs: first `{}`, conflicting `{}`",
            first.name(),
            conflicting.name(),
        ),
        ForeignSymbolContractDifference::Result { first, conflicting } => format!(
            "ABI result differs: first `{}`, conflicting `{}`",
            ForeignABIResultDisplay(first),
            ForeignABIResultDisplay(conflicting),
        ),
        ForeignSymbolContractDifference::ParameterCount { first, conflicting } => {
            format!("ABI parameter count differs: first `{first}`, conflicting `{conflicting}`",)
        }
        ForeignSymbolContractDifference::ParameterType {
            abi_slot,
            first,
            conflicting,
        } => format!(
            "ABI parameter slot {abi_slot} differs: first `{}`, conflicting `{}`",
            ForeignABIValueTypeDisplay(first),
            ForeignABIValueTypeDisplay(conflicting),
        ),
    }
}

/// Reader-facing spelling of every fact in one selected target description.
///
/// Difference detection compares the complete sealed [`TargetDescription`], so
/// its diagnostic spelling must not collapse distinct descriptions to their
/// shared platform configuration.
struct TargetDescriptionDisplay(TargetDescription);

impl fmt::Display for TargetDescriptionDisplay {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let description = self.0;
        write!(
            formatter,
            "{} target, configuration {}, foreign conventions [",
            description.target().name(),
            description.configuration(),
        )?;
        for (index, convention) in description
            .supported_foreign_calling_conventions()
            .iter()
            .enumerate()
        {
            if index != 0 {
                formatter.write_str(", ")?;
            }
            formatter.write_str(convention.name())?;
        }
        formatter.write_str("]")?;

        match description.c_abi() {
            Some(c_abi) => write!(
                formatter,
                ", C ABI (convention {}, Int {}, Size {}, pointer {})",
                c_abi.calling_convention().name(),
                ForeignABIValueTypeDisplay(ForeignABIValueType::Integer(c_abi.int())),
                ForeignABIValueTypeDisplay(ForeignABIValueType::Integer(c_abi.size())),
                ForeignABIValueTypeDisplay(ForeignABIValueType::Pointer(c_abi.pointer())),
            )?,
            None => formatter.write_str(", no C ABI")?,
        }
        match description.posix_abi() {
            Some(posix_abi) => write!(
                formatter,
                ", POSIX ABI (SSize {})",
                ForeignABIValueTypeDisplay(ForeignABIValueType::Integer(posix_abi.ssize())),
            ),
            None => formatter.write_str(", no POSIX ABI"),
        }
    }
}

/// Reader-facing spelling of one normalized foreign ABI result.
struct ForeignABIResultDisplay(ForeignABIResult);

impl fmt::Display for ForeignABIResultDisplay {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            ForeignABIResult::Void => formatter.write_str("void"),
            ForeignABIResult::Direct(value) => ForeignABIValueTypeDisplay(value).fmt(formatter),
        }
    }
}

/// Reader-facing spelling of one target-owned foreign ABI value type.
struct ForeignABIValueTypeDisplay(ForeignABIValueType);

impl fmt::Display for ForeignABIValueTypeDisplay {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            ForeignABIValueType::Integer(layout) => {
                let signedness = match layout.signedness() {
                    IntegerSignedness::Signed => "signed",
                    IntegerSignedness::Unsigned => "unsigned",
                };
                write!(
                    formatter,
                    "{signedness} {}-bit integer, {}-byte alignment",
                    layout.bit_width(),
                    layout.alignment_in_bytes(),
                )
            }
            ForeignABIValueType::Pointer(layout) => write!(
                formatter,
                "{}-bit pointer, {}-byte alignment",
                layout.bit_width(),
                layout.alignment_in_bytes(),
            ),
        }
    }
}

#[cfg(test)]
mod tests {
    use lace_target::{resolve_target, Target};

    use super::*;

    /// The target crate deliberately seals audited descriptions and currently
    /// exposes only one calling-convention case. Synthetic Boolean discriminants
    /// exercise the shared mismatch gate without fabricating invalid target ABI
    /// evidence or adding a public raw-parts constructor to checked occurrences.
    #[test]
    fn sealed_target_and_convention_difference_paths_preserve_their_order() {
        let target = resolve_target(Target::Host);
        let convention = ForeignCallingConvention::C;
        let mut differences = Vec::new();

        append_difference_if_values_disagree(&mut differences, false, true, |_, _| {
            ForeignSymbolContractDifference::SelectedTargetABI {
                first: target,
                conflicting: target,
            }
        });
        append_difference_if_values_disagree(&mut differences, false, true, |_, _| {
            ForeignSymbolContractDifference::CallingConvention {
                first: convention,
                conflicting: convention,
            }
        });

        assert!(matches!(
            differences.as_slice(),
            [
                ForeignSymbolContractDifference::SelectedTargetABI { .. },
                ForeignSymbolContractDifference::CallingConvention { .. },
            ],
        ));
    }

    #[test]
    fn shared_difference_gate_omits_equal_axis_values() {
        let mut differences = Vec::new();
        append_difference_if_values_disagree(&mut differences, 1_u8, 1_u8, |_, _| {
            unreachable!("equal facts do not construct a difference")
        });
        assert!(differences.is_empty());
    }
}
