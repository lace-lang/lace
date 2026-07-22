//! Authentication and semantic identity for target-owned type facilities.
//!
//! A `target(role)` declaration is intentionally only parsed evidence. Its
//! spelling and shape cannot grant compiler privilege: an ordinary source file
//! can reproduce both. This module authenticates the closed carrier and pointer
//! constructor vocabulary by combining each claim with the typed environment
//! role supplied by the compiler driver, that role's preallocated [`ModuleID`],
//! and the already resolved [`TargetDescription`]. Only a complete component
//! inventory is returned, so declaration binding can never publish a partially
//! trusted C or POSIX type family.
//!
//! [`TargetCarrier`] and [`TargetPointerConstructorID`] record semantic
//! identity, not physical representation. Width, alignment, signedness, and
//! pointer facts remain exclusively in [`TargetDescription`]; later
//! target-aware lowering must query the checked program's retained description
//! rather than infer layout from these names.

use std::collections::HashMap;

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{
    DeclarationSyntax, TargetFacilityDeclarationKindSyntax, TargetFacilityDeclarationSyntax,
    TargetFacilityTypeDeclarationSyntax,
};
use lace_target::TargetDescription;

use crate::kernel::KernelPrimitiveTypeDeclarations;
use crate::modules::{EnvironmentModuleRole, EnvironmentModuleSyntaxInput, SemanticModuleLayout};
use crate::{CheckedTypeTerm, DeclRef, KernelPrimitiveTypeRole, ModuleID};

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

/// Complete authenticated target-type knowledge for one checked program.
///
/// Absence is component-wide: a program that never activated C has no C
/// entries, while an activated C component contributes all three carriers plus
/// its pointer constructor or semantic checking fails. The same invariant
/// applies independently to POSIX's carrier.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedTargetFacilityRegistry {
    carriers: [Option<CheckedTargetCarrier>; 4],
    pointer_constructor: Option<CheckedTargetPointerConstructor>,
}

impl CheckedTargetFacilityRegistry {
    pub(crate) fn empty() -> Self {
        Self {
            carriers: [None; 4],
            pointer_constructor: None,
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
        assert_eq!(
            self.pointer_constructor.is_some(),
            activated_roles.contains(&EnvironmentModuleRole::C),
            "the pointer-constructor registry must exactly follow the complete C component",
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
}

/// One claim in the atomically authenticated target-facility inventory.
#[derive(Clone, Copy)]
pub(crate) enum AuthenticatedTargetFacilityClaim<'syntax> {
    Carrier(ValidatedTargetCarrierClaim<'syntax>),
    PointerConstructor(AuthenticatedTargetPointerConstructorClaim<'syntax>),
}

/// Closed roles participating in the current component transaction.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum TargetFacilityRole {
    Carrier(TargetCarrier),
    CPointer,
}

impl TargetFacilityRole {
    const ALL: [Self; 5] = [
        Self::Carrier(TargetCarrier::CInt),
        Self::Carrier(TargetCarrier::CSize),
        Self::Carrier(TargetCarrier::CRawPointer),
        Self::CPointer,
        Self::Carrier(TargetCarrier::POSIXSSize),
    ];

    fn from_role_name(name: &str) -> Option<Self> {
        if name == "c_pointer" {
            Some(Self::CPointer)
        } else {
            TargetCarrier::for_role_name(name).map(Self::Carrier)
        }
    }

    const fn environment_module_role(self) -> EnvironmentModuleRole {
        match self {
            Self::Carrier(carrier) => carrier.environment_module_role(),
            Self::CPointer => EnvironmentModuleRole::C,
        }
    }

    const fn role_name(self) -> &'static str {
        match self {
            Self::Carrier(carrier) => carrier.role_name(),
            Self::CPointer => "c_pointer",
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
            EnvironmentModuleRole::TestCore => true,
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
                    let (message, label) = if role_name == "c_equal" {
                        (
                            format!("target-facility role `{role_name}` is reserved for a later compiler increment"),
                            "this role is recognized but not authenticated by the current target-facility inventory".to_owned(),
                        )
                    } else {
                        (
                            format!("unknown target-facility role `{role_name}`"),
                            "this role is not part of the authenticated target-type facility vocabulary".to_owned(),
                        )
                    };
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        message,
                        Label::new(declaration.prefix().role().span(), label),
                    ));
                    continue;
                };

                let first_claim_span = seen.get(&facility).copied();
                seen.entry(facility).or_insert_with(|| declaration.span());

                if facility.environment_module_role() != role {
                    let subject = match facility {
                        TargetFacilityRole::Carrier(_) => "target-carrier",
                        TargetFacilityRole::CPointer => "target-pointer",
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
        for required in TargetFacilityRole::ALL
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
                };
                diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    message,
                    Label::new(component_span, label),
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
