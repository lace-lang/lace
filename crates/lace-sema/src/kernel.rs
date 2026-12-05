//! Trusted source bindings and irreducible contracts for the compiler kernel.
//!
//! The compiler supplies one separately typed syntax input whose primitive,
//! structural-family, and callable role claims pass two ordered gates.
//! Structural validation first authenticates a complete inventory without
//! semantic state. The checker then binds the five primitive names to canonical
//! program-owned terms, binds the structural tuple-family identity, and
//! resolves every written callable signature through those declarations. Exact
//! syntax identity, checked source evidence, and spans survive in the ordinary
//! declaration graph; a copied spelling in user or prelude source grants no
//! authority.
//!
//! [`contracts`] owns the exhaustive compiler vocabulary consumed by both
//! gates. This module then follows the bootstrap proof in reading order:
//! trusted input, structurally authenticated claims, semantically checked
//! evidence, and finally the complete registries published to later phases.
//!

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{
    DeclarationSyntax, KernelDeclarationKindSyntax, KernelDeclarationSyntax,
    KernelFunctionDeclarationSyntax, KernelTypeDeclarationSyntax, ModuleSyntax, ParameterSyntax,
};

use crate::declarations::{
    BoundKernelIntrinsicDeclaration, BoundKernelPrimitiveDeclaration,
    BoundKernelStructuralTypeDeclaration,
};
use crate::{
    CheckedTypeTerm, DeclRef, ModuleID, ScopeID, SemanticError, SemanticProgramID, TypeStore,
};

mod contracts;

pub use contracts::{
    KernelIntrinsic, KernelIntrinsicParameterContract, KernelIntrinsicSignature,
    KernelPrimitiveTypeRole, KernelStructuralTypeRole,
};

/// Stable diagnostic filename assigned to the compiler's embedded kernel source.
pub const EMBEDDED_KERNEL_SOURCE_NAME: &str = "<lace-kernel>";

/// Lace source naming the compiler's primitive, structural, and callable roles.
pub const EMBEDDED_KERNEL_SOURCE: &str = include_str!("../../../stdlib/kernel.lace");

/// One parsed compiler-kernel module supplied explicitly to semantic analysis.
///
/// This wrapper is the authority-bearing input boundary. A parsed module does
/// not gain kernel authority from its filename or declaration spellings; the
/// caller must deliberately assign it this role. Kernel source is one complete
/// plain compiler-owned file rather than a document-local sequence of chunks.
#[derive(Clone, Copy, Debug)]
pub struct KernelSyntaxInput<'syntax> {
    module: &'syntax ModuleSyntax,
}

impl<'syntax> KernelSyntaxInput<'syntax> {
    /// Assigns the trusted compiler-kernel role to one parsed module.
    pub fn new(module: &'syntax ModuleSyntax) -> Self {
        Self { module }
    }

    /// Returns the parsed module carrying trusted kernel claims.
    pub fn module(self) -> &'syntax ModuleSyntax {
        self.module
    }
}

/// One primitive claim whose role, kind, and name have all been validated.
#[derive(Clone, Copy)]
pub(crate) struct ValidatedKernelPrimitiveTypeClaim<'syntax> {
    role: KernelPrimitiveTypeRole,
    declaration: &'syntax KernelDeclarationSyntax,
    type_declaration: &'syntax KernelTypeDeclarationSyntax,
}

/// One structural-family claim whose role, kind, and name are validated.
#[derive(Clone, Copy)]
pub(crate) struct ValidatedKernelStructuralTypeClaim<'syntax> {
    role: KernelStructuralTypeRole,
    declaration: &'syntax KernelDeclarationSyntax,
    type_declaration: &'syntax KernelTypeDeclarationSyntax,
}

/// One callable claim whose role and complete source-level shape are valid.
#[derive(Clone, Copy)]
pub(crate) struct ValidatedKernelIntrinsicClaim<'syntax> {
    intrinsic: KernelIntrinsic,
    declaration: &'syntax KernelDeclarationSyntax,
    function_declaration: &'syntax KernelFunctionDeclarationSyntax,
}

impl<'syntax> ValidatedKernelIntrinsicClaim<'syntax> {
    /// Returns the compiler identity that authenticated this source claim.
    pub(crate) fn intrinsic(self) -> KernelIntrinsic {
        self.intrinsic
    }

    /// Returns the complete trusted declaration occurrence.
    pub(crate) fn declaration(self) -> &'syntax KernelDeclarationSyntax {
        self.declaration
    }

    /// Returns the bodyless callable syntax whose types await semantic checking.
    pub(crate) fn function_declaration(self) -> &'syntax KernelFunctionDeclarationSyntax {
        self.function_declaration
    }
}

impl<'syntax> ValidatedKernelPrimitiveTypeClaim<'syntax> {
    /// Returns the primitive role that authenticated this source claim.
    pub(crate) fn role(self) -> KernelPrimitiveTypeRole {
        self.role
    }

    /// Returns the complete trusted declaration occurrence.
    pub(crate) fn declaration(self) -> &'syntax KernelDeclarationSyntax {
        self.declaration
    }

    /// Returns the bodyless type syntax bound to the canonical primitive term.
    pub(crate) fn type_declaration(self) -> &'syntax KernelTypeDeclarationSyntax {
        self.type_declaration
    }
}

impl<'syntax> ValidatedKernelStructuralTypeClaim<'syntax> {
    /// Returns the compiler identity that authenticated this structural family.
    pub(crate) fn role(self) -> KernelStructuralTypeRole {
        self.role
    }

    /// Returns the complete trusted declaration occurrence.
    pub(crate) fn declaration(self) -> &'syntax KernelDeclarationSyntax {
        self.declaration
    }

    /// Returns the bodyless type syntax naming the structural family.
    pub(crate) fn type_declaration(self) -> &'syntax KernelTypeDeclarationSyntax {
        self.type_declaration
    }
}

/// A complete kernel syntax inventory validated before semantic state exists.
pub(crate) struct ValidatedKernelSyntax<'syntax> {
    component_span: Span,
    primitive_claims:
        [ValidatedKernelPrimitiveTypeClaim<'syntax>; KernelPrimitiveTypeRole::ALL.len()],
    structural_type_claims:
        [ValidatedKernelStructuralTypeClaim<'syntax>; KernelStructuralTypeRole::ALL.len()],
    intrinsic_claims: [ValidatedKernelIntrinsicClaim<'syntax>; KernelIntrinsic::ALL.len()],
}

/// Mutable inventory used only while validating one trusted kernel component.
///
/// Claimed roles and fully valid claims are deliberately separate. A malformed
/// known claim occupies its role for duplicate and missing-role purposes, but
/// cannot enter the product published after diagnostics are checked.
struct KernelSyntaxValidator<'syntax> {
    claimed_primitive_roles: [Option<Span>; KernelPrimitiveTypeRole::ALL.len()],
    valid_primitive_claims:
        [Option<ValidatedKernelPrimitiveTypeClaim<'syntax>>; KernelPrimitiveTypeRole::ALL.len()],
    claimed_structural_type_roles: [Option<Span>; KernelStructuralTypeRole::ALL.len()],
    valid_structural_type_claims:
        [Option<ValidatedKernelStructuralTypeClaim<'syntax>>; KernelStructuralTypeRole::ALL.len()],
    claimed_intrinsic_roles: [Option<Span>; KernelIntrinsic::ALL.len()],
    valid_intrinsic_claims:
        [Option<ValidatedKernelIntrinsicClaim<'syntax>>; KernelIntrinsic::ALL.len()],
    diagnostics: Vec<Diagnostic>,
}

impl<'syntax> ValidatedKernelSyntax<'syntax> {
    /// Validates trusted kernel structure without allocating semantic identity.
    ///
    /// Recognized role claims occupy their role even when their declaration
    /// kind or name is malformed. This prevents a single bad claim from also
    /// producing a misleading missing-role diagnostic. Diagnostics are emitted
    /// in source order, followed by genuinely absent roles in stable role order.
    pub(crate) fn validate(input: KernelSyntaxInput<'syntax>) -> Result<Self, SemanticError> {
        let mut validator = KernelSyntaxValidator::new();
        for declaration in input.module().declarations() {
            validator.inspect_declaration(declaration);
        }

        validator.finish(input.module().span())
    }

    /// Returns the trusted component extent retained for the published kernel.
    pub(crate) fn component_span(&self) -> Span {
        self.component_span
    }

    /// Returns the fully validated written claim for one required role.
    pub(crate) fn claim(
        &self,
        role: KernelPrimitiveTypeRole,
    ) -> ValidatedKernelPrimitiveTypeClaim<'syntax> {
        let claim = self.primitive_claims[role.ordinal()];
        assert_eq!(
            claim.role(),
            role,
            "a validated primitive registry slot must retain its authenticating role"
        );
        claim
    }

    /// Returns the validated written claim for one structural type family.
    pub(crate) fn structural_type_claim(
        &self,
        role: KernelStructuralTypeRole,
    ) -> ValidatedKernelStructuralTypeClaim<'syntax> {
        let claim = self.structural_type_claims[role.ordinal()];
        assert_eq!(
            claim.role(),
            role,
            "a validated structural registry slot retains its authenticating role"
        );
        claim
    }

    /// Returns the structurally validated written claim for one intrinsic.
    pub(crate) fn intrinsic_claim(
        &self,
        intrinsic: KernelIntrinsic,
    ) -> ValidatedKernelIntrinsicClaim<'syntax> {
        let claim = self.intrinsic_claims[intrinsic.ordinal()];
        assert_eq!(
            claim.intrinsic(),
            intrinsic,
            "a validated callable registry slot must retain its authenticating identity"
        );
        claim
    }
}

impl<'syntax> KernelSyntaxValidator<'syntax> {
    fn new() -> Self {
        Self {
            claimed_primitive_roles: [None; KernelPrimitiveTypeRole::ALL.len()],
            valid_primitive_claims: [None; KernelPrimitiveTypeRole::ALL.len()],
            claimed_structural_type_roles: [None; KernelStructuralTypeRole::ALL.len()],
            valid_structural_type_claims: [None; KernelStructuralTypeRole::ALL.len()],
            claimed_intrinsic_roles: [None; KernelIntrinsic::ALL.len()],
            valid_intrinsic_claims: [None; KernelIntrinsic::ALL.len()],
            diagnostics: Vec::new(),
        }
    }

    /// Classifies one declaration, then records at most one claim for its role.
    ///
    /// Diagnostics are appended while walking source order. Unknown roles do
    /// not occupy any known slot; malformed known roles do, which keeps later
    /// duplicate and missing-role behavior focused on the original defect.
    fn inspect_declaration(&mut self, declaration: &'syntax DeclarationSyntax) {
        let DeclarationSyntax::Kernel(kernel) = declaration else {
            self.diagnostics.push(Diagnostic::new(
                Severity::Error,
                "compiler kernel contains an ordinary declaration",
                Label::new(
                    declaration.span(),
                    "only `kernel(role)` declarations are allowed in compiler-owned kernel source",
                ),
            ));
            return;
        };
        let role_token = kernel.prefix().role();
        if let Some(role) = KernelPrimitiveTypeRole::from_role_name(role_token.text()) {
            self.inspect_primitive_claim(role, kernel, role_token.span());
            return;
        }
        if let Some(role) = KernelStructuralTypeRole::from_role_name(role_token.text()) {
            self.inspect_structural_type_claim(role, kernel, role_token.span());
            return;
        }
        if let Some(intrinsic) = KernelIntrinsic::from_role_name(role_token.text()) {
            self.inspect_intrinsic_claim(intrinsic, kernel, role_token.span());
            return;
        }

        self.diagnostics.push(Diagnostic::new(
            Severity::Error,
            format!("unknown compiler-kernel role `{}`", role_token.text()),
            Label::new(
                role_token.span(),
                "this role is not recognized by the compiler",
            ),
        ));
    }

    /// Records one primitive claim before checking its kind and fixed name.
    fn inspect_primitive_claim(
        &mut self,
        role: KernelPrimitiveTypeRole,
        kernel: &'syntax KernelDeclarationSyntax,
        role_span: Span,
    ) {
        let ordinal = role.ordinal();
        if let Some(first_role_span) = self.claimed_primitive_roles[ordinal] {
            self.diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!("duplicate compiler-kernel role `{}`", role.role_name()),
                    Label::new(role_span, "this role was already claimed"),
                )
                .with_secondary_label(Label::new(
                    first_role_span,
                    "the first claim for this role is here",
                )),
            );
            return;
        }
        self.claimed_primitive_roles[ordinal] = Some(role_span);
        self.validate_primitive_type_claim(role, kernel, role_span);
    }

    /// Records one structural-family claim before checking its kind and name.
    fn inspect_structural_type_claim(
        &mut self,
        role: KernelStructuralTypeRole,
        kernel: &'syntax KernelDeclarationSyntax,
        role_span: Span,
    ) {
        let ordinal = role.ordinal();
        if let Some(first_role_span) = self.claimed_structural_type_roles[ordinal] {
            self.diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!("duplicate compiler-kernel role `{}`", role.role_name()),
                    Label::new(role_span, "this role was already claimed"),
                )
                .with_secondary_label(Label::new(
                    first_role_span,
                    "the first claim for this role is here",
                )),
            );
            return;
        }
        self.claimed_structural_type_roles[ordinal] = Some(role_span);
        self.validate_structural_type_claim(role, kernel, role_span);
    }

    /// Records one callable claim before checking its closed signature shape.
    fn inspect_intrinsic_claim(
        &mut self,
        intrinsic: KernelIntrinsic,
        kernel: &'syntax KernelDeclarationSyntax,
        role_span: Span,
    ) {
        let ordinal = intrinsic.ordinal();
        if let Some(first_role_span) = self.claimed_intrinsic_roles[ordinal] {
            self.diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!("duplicate compiler-kernel role `{}`", intrinsic.role_name()),
                    Label::new(role_span, "this role was already claimed"),
                )
                .with_secondary_label(Label::new(
                    first_role_span,
                    "the first claim for this role is here",
                )),
            );
            return;
        }
        self.claimed_intrinsic_roles[ordinal] = Some(role_span);
        self.validate_intrinsic_claim(intrinsic, kernel, role_span);
    }

    /// Validates the declaration shape and fixed name of one known role.
    fn validate_primitive_type_claim(
        &mut self,
        role: KernelPrimitiveTypeRole,
        kernel: &'syntax KernelDeclarationSyntax,
        role_span: Span,
    ) {
        let Some(type_declaration) = self.validate_named_type_claim(
            role.role_name(),
            role.declaration_name(),
            kernel,
            role_span,
            "this primitive role requires `type` syntax",
            "this role fixes the primitive declaration name",
        ) else {
            return;
        };

        self.valid_primitive_claims[role.ordinal()] = Some(ValidatedKernelPrimitiveTypeClaim {
            role,
            declaration: kernel,
            type_declaration,
        });
    }

    /// Validates the declaration shape and fixed name of a structural family.
    ///
    /// Source deliberately declares only the family name. Variable arity is
    /// authority attached to the validated declaration identity later; it is
    /// not encoded by ordinary generic parameter syntax at this gate.
    fn validate_structural_type_claim(
        &mut self,
        role: KernelStructuralTypeRole,
        kernel: &'syntax KernelDeclarationSyntax,
        role_span: Span,
    ) {
        let Some(type_declaration) = self.validate_named_type_claim(
            role.role_name(),
            role.declaration_name(),
            kernel,
            role_span,
            "this structural type role requires `type` syntax",
            "this role fixes the structural type declaration name",
        ) else {
            return;
        };

        self.valid_structural_type_claims[role.ordinal()] =
            Some(ValidatedKernelStructuralTypeClaim {
                role,
                declaration: kernel,
                type_declaration,
            });
    }

    /// Validates the common source form shared by kernel type-level roles.
    ///
    /// Primitive and structural declarations deliberately publish different
    /// semantic products, but both require one exact bodyless type declaration.
    /// Keeping that syntactic contract here prevents their diagnostics from
    /// drifting while preserving category-specific explanatory labels.
    fn validate_named_type_claim(
        &mut self,
        role_name: &str,
        declaration_name: &str,
        kernel: &'syntax KernelDeclarationSyntax,
        role_span: Span,
        kind_role_label: &str,
        name_role_label: &str,
    ) -> Option<&'syntax KernelTypeDeclarationSyntax> {
        let KernelDeclarationKindSyntax::Type(type_declaration) = kernel.kind() else {
            let kind_span = match kernel.kind() {
                KernelDeclarationKindSyntax::Function(function) => {
                    function.signature().func_token().span()
                }
                KernelDeclarationKindSyntax::Type(_) => unreachable!(),
            };
            self.diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "compiler-kernel role `{}` requires a type declaration",
                        role_name
                    ),
                    Label::new(
                        kind_span,
                        format!("declare this role with `type {declaration_name};`"),
                    ),
                )
                .with_secondary_label(Label::new(role_span, kind_role_label)),
            );
            return None;
        };
        if type_declaration.name().text() != declaration_name {
            self.diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "compiler-kernel role `{}` must declare `{}`",
                        role_name, declaration_name
                    ),
                    Label::new(
                        type_declaration.name().span(),
                        format!("expected `{declaration_name}` for this role"),
                    ),
                )
                .with_secondary_label(Label::new(role_span, name_role_label)),
            );
            return None;
        }

        Some(type_declaration)
    }

    /// Validates the source-level callable contract available without types.
    ///
    /// This gate checks the declaration kind and fixed name, then the complete
    /// parameter-list syntax: arity, external labels, unique internal names,
    /// and explicit annotations. Internal names do not carry intrinsic
    /// identity, but they must still form a legal Lace signature. The written
    /// type expressions deliberately survive this gate without interpretation;
    /// primitive binding gives them meaning during semantic bootstrap.
    fn validate_intrinsic_claim(
        &mut self,
        intrinsic: KernelIntrinsic,
        kernel: &'syntax KernelDeclarationSyntax,
        role_span: Span,
    ) {
        let Some(function_declaration) =
            self.require_intrinsic_function_declaration(intrinsic, kernel, role_span)
        else {
            return;
        };
        if !self.intrinsic_declaration_has_fixed_name(intrinsic, function_declaration, role_span) {
            return;
        }
        if !self.intrinsic_parameters_have_required_syntax(
            intrinsic,
            function_declaration,
            role_span,
        ) {
            return;
        }

        self.valid_intrinsic_claims[intrinsic.ordinal()] = Some(ValidatedKernelIntrinsicClaim {
            intrinsic,
            declaration: kernel,
            function_declaration,
        });
    }

    /// Requires one callable role to use function-declaration syntax.
    fn require_intrinsic_function_declaration(
        &mut self,
        intrinsic: KernelIntrinsic,
        kernel: &'syntax KernelDeclarationSyntax,
        role_span: Span,
    ) -> Option<&'syntax KernelFunctionDeclarationSyntax> {
        let KernelDeclarationKindSyntax::Function(function_declaration) = kernel.kind() else {
            let KernelDeclarationKindSyntax::Type(type_declaration) = kernel.kind() else {
                unreachable!("kernel syntax has exactly two declaration kinds")
            };
            self.diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "compiler-kernel role `{}` requires a function declaration",
                        intrinsic.role_name()
                    ),
                    Label::new(
                        type_declaration.type_token().span(),
                        format!(
                            "declare this role with `func {}`",
                            intrinsic.declaration_name()
                        ),
                    ),
                )
                .with_secondary_label(Label::new(
                    role_span,
                    "this intrinsic role requires `func` syntax",
                )),
            );
            return None;
        };

        Some(function_declaration)
    }

    /// Checks the fixed source name owned by an intrinsic identity.
    fn intrinsic_declaration_has_fixed_name(
        &mut self,
        intrinsic: KernelIntrinsic,
        function_declaration: &KernelFunctionDeclarationSyntax,
        role_span: Span,
    ) -> bool {
        let signature = function_declaration.signature();
        if signature.name().text() != intrinsic.declaration_name() {
            self.diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "compiler-kernel role `{}` must declare `{}`",
                        intrinsic.role_name(),
                        intrinsic.declaration_name()
                    ),
                    Label::new(
                        signature.name().span(),
                        format!("expected `{}` for this role", intrinsic.declaration_name()),
                    ),
                )
                .with_secondary_label(Label::new(
                    role_span,
                    "this role fixes the intrinsic declaration name",
                )),
            );
            return false;
        }

        true
    }

    /// Checks the parameter-list syntax needed before type resolution.
    ///
    /// Arity must match before parameter slots can be paired with their static
    /// contracts. Once paired, three independent checks accumulate diagnostics
    /// in source order rather than hiding one malformed slot behind another.
    fn intrinsic_parameters_have_required_syntax(
        &mut self,
        intrinsic: KernelIntrinsic,
        function_declaration: &KernelFunctionDeclarationSyntax,
        role_span: Span,
    ) -> bool {
        let signature = function_declaration.signature();
        let expected = intrinsic.signature();
        let written_parameters = signature.parameters().parameters();
        if written_parameters.len() != expected.parameters().len() {
            self.diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "compiler-kernel role `{}` requires {} parameters",
                        intrinsic.role_name(),
                        expected.parameters().len()
                    ),
                    Label::new(
                        signature.parameters().span(),
                        format!(
                            "this declaration has {} parameters",
                            written_parameters.len()
                        ),
                    ),
                )
                .with_secondary_label(Label::new(
                    role_span,
                    "this role fixes the intrinsic callable signature",
                )),
            );
            return false;
        }

        let mut first_internal_names = std::collections::HashMap::<&str, Span>::new();
        let mut shape_is_valid = true;
        for (ordinal, (written, expected)) in written_parameters
            .iter()
            .zip(expected.parameters())
            .enumerate()
        {
            shape_is_valid &=
                self.record_unique_intrinsic_parameter_name(written, &mut first_internal_names);
            shape_is_valid &= self.intrinsic_parameter_has_required_label(
                intrinsic, ordinal, written, *expected, role_span,
            );
            shape_is_valid &=
                self.intrinsic_parameter_has_explicit_type(intrinsic, ordinal, written, role_span);
        }

        shape_is_valid
    }

    /// Records an internal name, diagnosing a repeated parameter binding.
    fn record_unique_intrinsic_parameter_name<'name>(
        &mut self,
        written: &'name ParameterSyntax,
        first_internal_names: &mut std::collections::HashMap<&'name str, Span>,
    ) -> bool {
        if let Some(first_span) = first_internal_names.get(written.internal_name().text()) {
            self.diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "duplicate internal parameter name `{}`",
                        written.internal_name().text()
                    ),
                    Label::new(
                        written.internal_name().span(),
                        "this internal name is repeated",
                    ),
                )
                .with_secondary_label(Label::new(*first_span, "first declared here")),
            );
            return false;
        }

        first_internal_names.insert(
            written.internal_name().text(),
            written.internal_name().span(),
        );
        true
    }

    /// Checks the external label that participates in callable identity.
    fn intrinsic_parameter_has_required_label(
        &mut self,
        intrinsic: KernelIntrinsic,
        ordinal: usize,
        written: &ParameterSyntax,
        expected: KernelIntrinsicParameterContract,
        role_span: Span,
    ) -> bool {
        let actual_label = written.external_label().map(|label| label.text());
        if actual_label == expected.external_label() {
            return true;
        }

        let (span, label) = match written.external_label() {
            Some(label) => (
                label.span(),
                match expected.external_label() {
                    Some(expected) => format!("expected external label `{expected}`"),
                    None => "this intrinsic parameter is positional".to_owned(),
                },
            ),
            None => (
                written.internal_name().span(),
                format!(
                    "write external label `{}` before this internal name",
                    expected
                        .external_label()
                        .expect("a missing label mismatch requires an expected label")
                ),
            ),
        };
        let message = match expected.external_label() {
            Some(expected) => format!(
                "compiler-kernel role `{}` parameter {} must use external label `{expected}`",
                intrinsic.role_name(),
                ordinal + 1
            ),
            None => format!(
                "compiler-kernel role `{}` parameter {} must be unlabeled",
                intrinsic.role_name(),
                ordinal + 1
            ),
        };
        self.diagnostics.push(
            Diagnostic::new(Severity::Error, message, Label::new(span, label))
                .with_secondary_label(Label::new(
                    role_span,
                    "this role fixes the intrinsic callable signature",
                )),
        );
        false
    }

    /// Requires an annotation whose meaning can be resolved after binding.
    fn intrinsic_parameter_has_explicit_type(
        &mut self,
        intrinsic: KernelIntrinsic,
        ordinal: usize,
        written: &ParameterSyntax,
        role_span: Span,
    ) -> bool {
        if written.type_expression().is_some() {
            return true;
        }

        self.diagnostics.push(
            Diagnostic::new(
                Severity::Error,
                format!(
                    "compiler-kernel role `{}` parameter {} must declare a type",
                    intrinsic.role_name(),
                    ordinal + 1
                ),
                Label::new(
                    written.span(),
                    "a kernel callable parameter cannot use a contextual type",
                ),
            )
            .with_secondary_label(Label::new(
                role_span,
                "this role fixes the intrinsic callable signature",
            )),
        );
        false
    }

    /// Adds stable missing-role diagnostics, then publishes only a full product.
    fn finish(
        mut self,
        component_span: Span,
    ) -> Result<ValidatedKernelSyntax<'syntax>, SemanticError> {
        for role in KernelPrimitiveTypeRole::ALL.iter().copied() {
            if self.claimed_primitive_roles[role.ordinal()].is_none() {
                self.diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!("missing compiler-kernel role `{}`", role.role_name()),
                    Label::new(
                        component_span,
                        format!(
                            "the compiler-owned kernel must claim `{}` exactly once",
                            role.role_name()
                        ),
                    ),
                ));
            }
        }
        for role in KernelStructuralTypeRole::ALL.iter().copied() {
            if self.claimed_structural_type_roles[role.ordinal()].is_none() {
                self.diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!("missing compiler-kernel role `{}`", role.role_name()),
                    Label::new(
                        component_span,
                        format!(
                            "the compiler-owned kernel must claim `{}` exactly once",
                            role.role_name()
                        ),
                    ),
                ));
            }
        }
        for intrinsic in KernelIntrinsic::ALL.iter().copied() {
            if self.claimed_intrinsic_roles[intrinsic.ordinal()].is_none() {
                self.diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!("missing compiler-kernel role `{}`", intrinsic.role_name()),
                    Label::new(
                        component_span,
                        format!(
                            "the compiler-owned kernel must claim `{}` exactly once",
                            intrinsic.role_name()
                        ),
                    ),
                ));
            }
        }

        if !self.diagnostics.is_empty() {
            return Err(SemanticError {
                diagnostics: self.diagnostics,
            });
        }

        let [Some(type_type), Some(unit_type), Some(bool_type), Some(int_type), Some(int32_type)] =
            self.valid_primitive_claims
        else {
            unreachable!("diagnostic-free kernel validation completed every primitive role")
        };
        let [Some(tuple_type)] = self.valid_structural_type_claims else {
            unreachable!("diagnostic-free kernel validation completed every structural role")
        };
        let [Some(widen), Some(add), Some(subtract), Some(multiply), Some(divide), Some(remainder), Some(int32_less_than), Some(int_add), Some(int_subtract), Some(int_less_than), Some(trap), Some(int_multiply)] =
            self.valid_intrinsic_claims
        else {
            unreachable!("diagnostic-free kernel validation completed every intrinsic role")
        };
        Ok(ValidatedKernelSyntax {
            component_span,
            primitive_claims: [type_type, unit_type, bool_type, int_type, int32_type],
            structural_type_claims: [tuple_type],
            intrinsic_claims: [
                widen,
                add,
                subtract,
                multiply,
                divide,
                remainder,
                int32_less_than,
                int_add,
                int_subtract,
                int_less_than,
                trap,
                int_multiply,
            ],
        })
    }
}

/// One owner-qualified parameter in a checked intrinsic signature.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedKernelIntrinsicParameter {
    external_label: Option<String>,
    checked_type: CheckedTypeTerm,
}

impl CheckedKernelIntrinsicParameter {
    pub(crate) fn new(external_label: Option<String>, checked_type: CheckedTypeTerm) -> Self {
        Self {
            external_label,
            checked_type,
        }
    }

    /// Returns the external label represented by this parameter.
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns this parameter's owner-qualified type.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// One source-derived, owner-qualified compiler-kernel callable signature.
///
/// Unlike the program-independent [`KernelIntrinsicSignature`], this value is
/// resolved from written kernel type expressions through one program's exact
/// primitive declarations. Declaration content retains it only after semantic
/// bootstrap has compared it with the independent identity-owned contract.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedKernelIntrinsicSignature {
    parameters: Vec<CheckedKernelIntrinsicParameter>,
    return_type: CheckedTypeTerm,
}

impl CheckedKernelIntrinsicSignature {
    pub(crate) fn new(
        parameters: Vec<CheckedKernelIntrinsicParameter>,
        return_type: CheckedTypeTerm,
    ) -> Self {
        Self {
            parameters,
            return_type,
        }
    }

    /// Returns owner-qualified parameters in declaration order.
    pub fn parameters(&self) -> &[CheckedKernelIntrinsicParameter] {
        &self.parameters
    }

    /// Returns the owner-qualified result type of the callable.
    ///
    pub const fn return_type(&self) -> CheckedTypeTerm {
        self.return_type
    }
}

/// One authenticated callable claim paired with its checked source evidence.
///
/// This product can be constructed only after semantic bootstrap has resolved
/// the claim's written signature and found no diagnostics. Declaration binding
/// consumes the product whole, so intrinsic identity, syntax provenance, and
/// checked evidence cannot be supplied as unrelated parallel arguments.
#[derive(Clone)]
pub(crate) struct CheckedKernelIntrinsicClaim<'syntax> {
    program: SemanticProgramID,
    validated: ValidatedKernelIntrinsicClaim<'syntax>,
    checked_signature: CheckedKernelIntrinsicSignature,
}

impl<'syntax> CheckedKernelIntrinsicClaim<'syntax> {
    /// Pairs one structurally authenticated claim with matching checked evidence.
    pub(crate) fn new(
        program: SemanticProgramID,
        validated: ValidatedKernelIntrinsicClaim<'syntax>,
        checked_signature: CheckedKernelIntrinsicSignature,
        types: &TypeStore,
    ) -> Self {
        assert!(
            types.belongs_to_program(program),
            "checked kernel evidence requires its program's type store"
        );
        let contract = validated.intrinsic().signature();
        assert_eq!(
            checked_signature.parameters().len(),
            contract.parameters().len(),
            "checked kernel evidence must preserve the authenticated arity"
        );
        for (checked, expected) in checked_signature
            .parameters()
            .iter()
            .zip(contract.parameters())
        {
            assert_eq!(
                checked.external_label(),
                expected.external_label(),
                "checked kernel evidence must preserve authenticated labels"
            );
            assert_eq!(
                checked.checked_type(),
                expected.type_role().checked_type(types),
                "checked kernel evidence must match the identity-owned parameter type"
            );
        }
        assert_eq!(
            checked_signature.return_type(),
            contract.return_type_role().checked_type(types),
            "checked kernel evidence must match the identity-owned result type"
        );

        Self {
            program,
            validated,
            checked_signature,
        }
    }

    /// Returns whether every checked identity belongs to one semantic program.
    pub(crate) fn belongs_to_program(&self, program: SemanticProgramID) -> bool {
        self.program == program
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

    /// Returns the compiler identity that authenticated this declaration.
    pub(crate) fn intrinsic(&self) -> KernelIntrinsic {
        self.validated.intrinsic()
    }

    /// Returns the complete trusted source declaration.
    pub(crate) fn declaration(&self) -> &'syntax KernelDeclarationSyntax {
        self.validated.declaration()
    }

    /// Returns the authenticated bodyless callable syntax.
    pub(crate) fn function_declaration(&self) -> &'syntax KernelFunctionDeclarationSyntax {
        self.validated.function_declaration()
    }

    /// Returns the checked source signature retained by declaration content.
    pub(crate) fn checked_signature(&self) -> &CheckedKernelIntrinsicSignature {
        &self.checked_signature
    }
}

/// Complete program-owned declaration registry for kernel primitive types.
///
/// Construction consumes owner-and-role-bearing bound declarations, places
/// each reference in its role-owned slot, and rejects foreign, duplicate, or
/// missing entries. Array position is storage only; it grants no authority.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct KernelPrimitiveTypeDeclarations {
    program: SemanticProgramID,
    declarations: [DeclRef; KernelPrimitiveTypeRole::ALL.len()],
}

impl KernelPrimitiveTypeDeclarations {
    /// Constructs one complete same-program primitive declaration registry.
    ///
    /// Bindings may arrive in any order. Their sealed roles select storage
    /// slots; repeated roles, missing roles, and foreign owners are rejected.
    pub(crate) fn new(
        program: SemanticProgramID,
        bindings: [BoundKernelPrimitiveDeclaration; KernelPrimitiveTypeRole::ALL.len()],
    ) -> Self {
        let mut declarations = [None; KernelPrimitiveTypeRole::ALL.len()];
        for binding in bindings {
            assert_eq!(
                binding.program(),
                program,
                "a primitive registry rejects foreign-program bindings"
            );
            assert!(
                binding.declaration().belongs_to_program(program),
                "a primitive registry rejects foreign-program declarations"
            );
            let slot = &mut declarations[binding.role().ordinal()];
            assert!(
                slot.replace(binding.declaration()).is_none(),
                "a primitive registry rejects duplicate role bindings"
            );
        }
        let declarations = declarations.map(|declaration| {
            declaration.expect("a primitive registry requires one binding for every role")
        });
        Self {
            program,
            declarations,
        }
    }

    /// Returns whether the registry and every reference share one owner.
    pub(crate) fn belongs_to_program(self, program: SemanticProgramID) -> bool {
        self.program == program
            && self
                .declarations
                .iter()
                .all(|declaration| declaration.belongs_to_program(program))
    }

    /// Returns the exact declaration bound to one compiler-known role.
    pub fn declaration(self, role: KernelPrimitiveTypeRole) -> DeclRef {
        self.declarations[role.ordinal()]
    }

    /// Returns one authenticated primitive's canonical type in the same program.
    ///
    /// Requiring this complete source-backed registry prevents privileged
    /// clients from treating an unbootstrapped built-in descriptor as kernel
    /// authentication. The owner check also prevents a registry from one
    /// checked program from lending authority to another program's type store.
    pub(crate) fn checked_type(
        self,
        role: KernelPrimitiveTypeRole,
        types: &TypeStore,
    ) -> CheckedTypeTerm {
        assert!(
            types.belongs_to_program(self.program),
            "kernel primitive evidence and its canonical type store share one program",
        );
        role.checked_type(types)
    }

    /// Returns whether a module identity shares this authenticated program owner.
    pub(crate) fn shares_program_with_module(self, module: ModuleID) -> bool {
        module.belongs_to(self.program)
    }
}

/// Complete declaration registry for source-backed structural type families.
///
/// The sealed role carried by each bound declaration selects the registry slot.
/// Exact declaration identity is the capability later tuple semantics consume;
/// neither the source name nor an ordinary declaration reference can stand in
/// for this registry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct KernelStructuralTypeDeclarations {
    program: SemanticProgramID,
    declarations: [DeclRef; KernelStructuralTypeRole::ALL.len()],
}

impl KernelStructuralTypeDeclarations {
    /// Constructs one complete same-program structural declaration registry.
    pub(crate) fn new(
        program: SemanticProgramID,
        bindings: [BoundKernelStructuralTypeDeclaration; KernelStructuralTypeRole::ALL.len()],
    ) -> Self {
        let mut declarations = [None; KernelStructuralTypeRole::ALL.len()];
        for binding in bindings {
            assert_eq!(
                binding.program(),
                program,
                "a structural type registry rejects foreign-program bindings"
            );
            assert!(
                binding.declaration().belongs_to_program(program),
                "a structural type registry rejects foreign-program declarations"
            );
            let slot = &mut declarations[binding.role().ordinal()];
            assert!(
                slot.replace(binding.declaration()).is_none(),
                "a structural type registry rejects duplicate role bindings"
            );
        }
        let declarations = declarations.map(|declaration| {
            declaration.expect("a structural type registry requires every role")
        });
        Self {
            program,
            declarations,
        }
    }

    /// Returns whether the registry and every reference share one owner.
    pub(crate) fn belongs_to_program(self, program: SemanticProgramID) -> bool {
        self.program == program
            && self
                .declarations
                .iter()
                .all(|declaration| declaration.belongs_to_program(program))
    }

    /// Returns the exact declaration authenticated for one structural family.
    pub fn declaration(self, role: KernelStructuralTypeRole) -> DeclRef {
        self.declarations[role.ordinal()]
    }
}

/// Complete declaration registry for source-backed intrinsic callables.
///
/// Construction consumes owner-and-identity-bearing bound declarations, places
/// each reference in its identity-owned slot, and rejects foreign, duplicate,
/// or missing entries. Array position is storage only; it grants no authority.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct KernelIntrinsicDeclarations {
    program: SemanticProgramID,
    declarations: [DeclRef; KernelIntrinsic::ALL.len()],
}

impl KernelIntrinsicDeclarations {
    /// Constructs one complete same-program intrinsic declaration registry.
    ///
    /// Bindings may arrive in any order. Their sealed identities select storage
    /// slots; repeated identities, missing identities, and foreign owners are
    /// rejected.
    pub(crate) fn new(
        program: SemanticProgramID,
        bindings: [BoundKernelIntrinsicDeclaration; KernelIntrinsic::ALL.len()],
    ) -> Self {
        let mut declarations = [None; KernelIntrinsic::ALL.len()];
        for binding in bindings {
            assert_eq!(
                binding.program(),
                program,
                "an intrinsic registry rejects foreign-program bindings"
            );
            assert!(
                binding.declaration().belongs_to_program(program),
                "an intrinsic registry rejects foreign-program declarations"
            );
            let slot = &mut declarations[binding.intrinsic().ordinal()];
            assert!(
                slot.replace(binding.declaration()).is_none(),
                "an intrinsic registry rejects duplicate identity bindings"
            );
        }
        let declarations = declarations.map(|declaration| {
            declaration.expect("an intrinsic registry requires one binding for every identity")
        });
        Self {
            program,
            declarations,
        }
    }

    /// Returns whether the registry and every reference share one owner.
    pub(crate) fn belongs_to_program(self, program: SemanticProgramID) -> bool {
        self.program == program
            && self
                .declarations
                .iter()
                .all(|declaration| declaration.belongs_to_program(program))
    }

    /// Returns the exact source-backed declaration for one intrinsic identity.
    pub fn declaration(self, intrinsic: KernelIntrinsic) -> DeclRef {
        self.declarations[intrinsic.ordinal()]
    }
}

/// Successfully bootstrapped compiler-kernel knowledge.
///
/// Construction is atomic: this product exists only after every primitive,
/// structural-family, and callable claim has been authenticated, every type
/// declaration has been bound, and every callable's checked source signature
/// has matched its identity-owned contract.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckedKernel {
    program: SemanticProgramID,
    component_span: Span,
    declaration_scope: ScopeID,
    primitive_type_declarations: KernelPrimitiveTypeDeclarations,
    structural_type_declarations: KernelStructuralTypeDeclarations,
    intrinsic_declarations: KernelIntrinsicDeclarations,
}

impl CheckedKernel {
    /// Publishes one complete kernel boundary for a semantic revision.
    ///
    /// The declaration scope and all three complete registries must share the
    /// revision owner. The component span retains independent source identity.
    pub(crate) fn new(
        program: SemanticProgramID,
        component_span: Span,
        declaration_scope: ScopeID,
        primitive_type_declarations: KernelPrimitiveTypeDeclarations,
        structural_type_declarations: KernelStructuralTypeDeclarations,
        intrinsic_declarations: KernelIntrinsicDeclarations,
    ) -> Self {
        assert!(
            declaration_scope.belongs_to(program),
            "checked kernel publication requires a same-program declaration scope"
        );
        assert!(
            primitive_type_declarations.belongs_to_program(program),
            "checked kernel publication requires same-program primitive declarations"
        );
        assert!(
            structural_type_declarations.belongs_to_program(program),
            "checked kernel publication requires same-program structural declarations"
        );
        assert!(
            intrinsic_declarations.belongs_to_program(program),
            "checked kernel publication requires same-program intrinsic declarations"
        );
        Self {
            program,
            component_span,
            declaration_scope,
            primitive_type_declarations,
            structural_type_declarations,
            intrinsic_declarations,
        }
    }

    /// Returns the parsed extent of the trusted kernel component.
    pub fn component_span(self) -> Span {
        self.component_span
    }

    /// Returns the lexical scope containing kernel declarations.
    pub fn declaration_scope(self) -> ScopeID {
        self.declaration_scope
    }

    /// Returns the complete source-backed primitive role registry.
    pub fn primitive_type_declarations(self) -> KernelPrimitiveTypeDeclarations {
        self.primitive_type_declarations
    }

    /// Returns the complete source-backed structural family registry.
    pub fn structural_type_declarations(self) -> KernelStructuralTypeDeclarations {
        self.structural_type_declarations
    }

    /// Returns the complete source-backed intrinsic declaration registry.
    pub fn intrinsic_declarations(self) -> KernelIntrinsicDeclarations {
        self.intrinsic_declarations
    }
}
