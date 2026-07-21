//! Authentication and semantic identity for target-owned carrier types.
//!
//! A `target(role)` declaration is intentionally only parsed evidence. Its
//! spelling and shape cannot grant compiler privilege: an ordinary source file
//! can reproduce both. This module authenticates the closed carrier vocabulary
//! by combining each claim with the typed environment role supplied by the
//! compiler driver, that role's preallocated [`ModuleID`], and the already
//! resolved [`TargetDescription`]. Only a complete component inventory is
//! returned, so declaration binding can never publish a partially trusted C or
//! POSIX type family.
//!
//! [`TargetCarrier`] records semantic identity, not physical representation.
//! Width, alignment, signedness, and pointer facts remain exclusively in
//! [`TargetDescription`]; later target-aware lowering must query the checked
//! program's retained description rather than infer layout from these names.

use std::collections::HashMap;

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_syntax::{
    DeclarationSyntax, TargetFacilityDeclarationKindSyntax, TargetFacilityDeclarationSyntax,
    TargetFacilityTypeDeclarationSyntax,
};
use lace_target::TargetDescription;

use crate::modules::{EnvironmentModuleRole, EnvironmentModuleSyntaxInput, SemanticModuleLayout};
use crate::{CheckedTypeTerm, DeclRef, ModuleID};

/// Canonical identity of one authenticated target-owned carrier type.
///
/// This exhaustive set is deliberately narrower than the parsed target-role
/// vocabulary. Generic `C.Ptr<T>` and target operations remain reserved for
/// their owning increments; accepting them here would silently commit this
/// registry to semantics that have not yet been designed.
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

/// Complete authenticated target-carrier knowledge for one checked program.
///
/// Absence is component-wide: a program that never activated C has no C
/// entries, while an activated C component contributes all three or semantic
/// checking fails. The same invariant applies independently to POSIX.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedTargetFacilityRegistry {
    carriers: [Option<CheckedTargetCarrier>; 4],
}

impl CheckedTargetFacilityRegistry {
    pub(crate) fn empty() -> Self {
        Self {
            carriers: [None; 4],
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

    /// Asserts the complete-or-absent invariant before program publication.
    pub(crate) fn assert_complete_for_activated_roles(
        &self,
        activated_roles: impl IntoIterator<Item = EnvironmentModuleRole>,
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
    }

    /// Iterates authenticated entries in deterministic carrier order.
    pub fn carriers(&self) -> impl Iterator<Item = &CheckedTargetCarrier> {
        self.carriers.iter().flatten()
    }

    /// Returns checked evidence for one carrier when its component was activated.
    pub fn carrier(&self, carrier: TargetCarrier) -> Option<&CheckedTargetCarrier> {
        self.carriers[carrier.index()].as_ref()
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

/// Authenticates every activated target component without publishing bindings.
///
/// The returned list exists only when every recognized claim has the exact
/// module, kind, name, and arity required by its compiler identity and every
/// activated component is complete. Malformed recognized claims occupy their
/// role for completeness accounting so one mistake receives one useful
/// diagnostic instead of a secondary “missing role” cascade.
pub(crate) fn authenticate_target_carriers<'syntax>(
    environment_modules: &'syntax [EnvironmentModuleSyntaxInput<'syntax>],
    module_layout: &SemanticModuleLayout,
    target_description: TargetDescription,
) -> Result<Vec<ValidatedTargetCarrierClaim<'syntax>>, Vec<Diagnostic>> {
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
            EnvironmentModuleRole::TestCore => true,
        };
        assert!(
            target_supports_role,
            "semantic input validation must reject target modules unsupported by the resolved target"
        );

        let module = module_layout
            .environment_id(role)
            .expect("every activated component has one preallocated module identity");
        let mut seen = HashMap::<TargetCarrier, lace_source::Span>::new();

        for chunk in environment.module().chunks() {
            for declaration in chunk.module().declarations() {
                let DeclarationSyntax::TargetFacility(declaration) = declaration else {
                    continue;
                };
                let role_name = declaration.prefix().role().text();
                let Some(carrier) = TargetCarrier::for_role_name(role_name) else {
                    let (message, label) = if matches!(role_name, "c_pointer" | "c_equal") {
                        (
                            format!("target-facility role `{role_name}` is reserved for a later compiler increment"),
                            "this role is recognized but not authenticated by the scalar and raw-pointer carrier facility".to_owned(),
                        )
                    } else {
                        (
                            format!("unknown target-carrier role `{role_name}`"),
                            "this role is not part of the authenticated scalar and raw-pointer carrier vocabulary".to_owned(),
                        )
                    };
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        message,
                        Label::new(declaration.prefix().role().span(), label),
                    ));
                    continue;
                };

                let first_claim_span = seen.get(&carrier).copied();
                seen.entry(carrier).or_insert_with(|| declaration.span());

                if carrier.environment_module_role() != role {
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        format!(
                            "target-carrier role `{}` belongs to the {} environment module",
                            carrier.role_name(),
                            module_role_name(carrier.environment_module_role()),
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

                claims.push(ValidatedTargetCarrierClaim {
                    carrier,
                    module,
                    code_block_index: chunk.code_block_index(),
                    declaration,
                    type_declaration,
                });
            }
        }

        let component_span = environment
            .module()
            .chunks()
            .first()
            .map(|chunk| chunk.module().span());
        for required in TargetCarrier::ALL
            .into_iter()
            .filter(|carrier| carrier.environment_module_role() == role)
        {
            if !seen.contains_key(&required) {
                let component_span = component_span.expect(
                    "semantic input validation requires source for an activated target component",
                );
                diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "compiler {} component is missing target-carrier role `{}`",
                        module_role_name(role),
                        required.role_name(),
                    ),
                    Label::new(
                        component_span,
                        format!(
                            "this component must declare `target({}) type {};`",
                            required.role_name(),
                            required.declaration_name(),
                        ),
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

fn module_role_name(role: EnvironmentModuleRole) -> &'static str {
    match role {
        EnvironmentModuleRole::TestCore => "TestCore",
        EnvironmentModuleRole::C => "C",
        EnvironmentModuleRole::POSIX => "POSIX",
    }
}
