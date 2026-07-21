//! Trusted source bindings and irreducible contracts for the compiler kernel.
//!
//! The compiler supplies one separately typed syntax input whose primitive and
//! callable role claims pass two ordered gates. Structural validation first
//! authenticates a complete ten-role inventory without semantic state. The
//! checker then binds the five primitive names to canonical program-owned terms
//! and resolves every written callable signature through those declarations.
//! Exact syntax identity, checked source evidence, and spans survive in the
//! ordinary declaration graph; a copied spelling in user or prelude source
//! grants no authority.
//!

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{
    DeclarationSyntax, KernelDeclarationKindSyntax, KernelDeclarationSyntax,
    KernelFunctionDeclarationSyntax, KernelTypeDeclarationSyntax, ModuleSyntax, ParameterSyntax,
};

use crate::{BuiltinType, CheckedTypeTerm, DeclRef, ScopeID, SemanticError, TypeStore};

/// Stable diagnostic filename assigned to the compiler's embedded kernel source.
pub const EMBEDDED_KERNEL_SOURCE_NAME: &str = "<lace-kernel>";

/// Lace source that names the compiler's primitive and intrinsic bindings.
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
    pub(crate) const fn ordinal(self) -> usize {
        match self {
            Self::Type => 0,
            Self::Unit => 1,
            Self::Bool => 2,
            Self::Int => 3,
            Self::Int32 => 4,
        }
    }

    fn from_role_name(name: &str) -> Option<Self> {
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

/// Complete program-owned declaration registry for kernel primitive types.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct KernelPrimitiveTypeRoles {
    declarations: [DeclRef; KernelPrimitiveTypeRole::ALL.len()],
}

/// Complete declaration registry for source-backed intrinsic callables.
///
/// The array is private so clients cannot publish a partial or reordered role
/// map. Each declaration has already passed structural authentication and
/// checked-signature comparison before this product can be constructed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct KernelIntrinsicDeclarations {
    declarations: [DeclRef; KernelIntrinsic::ALL.len()],
}

impl KernelIntrinsicDeclarations {
    pub(crate) fn new(declarations: [DeclRef; KernelIntrinsic::ALL.len()]) -> Self {
        Self { declarations }
    }

    /// Returns the exact source-backed declaration for one intrinsic identity.
    pub fn declaration(self, intrinsic: KernelIntrinsic) -> DeclRef {
        self.declarations[intrinsic.ordinal()]
    }
}

impl KernelPrimitiveTypeRoles {
    pub(crate) fn new(declarations: [DeclRef; KernelPrimitiveTypeRole::ALL.len()]) -> Self {
        Self { declarations }
    }

    /// Returns the exact declaration bound to one compiler-known role.
    pub fn declaration(self, role: KernelPrimitiveTypeRole) -> DeclRef {
        self.declarations[role.ordinal()]
    }
}

/// Successfully bootstrapped compiler-kernel knowledge.
///
/// Construction is atomic: this product exists only after every primitive and
/// callable claim has been structurally authenticated, every primitive has
/// been bound, and every callable's checked source signature has matched its
/// identity-owned contract.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckedKernel {
    component_span: Span,
    declaration_scope: ScopeID,
    primitive_types: KernelPrimitiveTypeRoles,
    intrinsic_declarations: KernelIntrinsicDeclarations,
}

impl CheckedKernel {
    pub(crate) fn new(
        component_span: Span,
        declaration_scope: ScopeID,
        primitive_types: KernelPrimitiveTypeRoles,
        intrinsic_declarations: KernelIntrinsicDeclarations,
    ) -> Self {
        Self {
            component_span,
            declaration_scope,
            primitive_types,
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
    pub fn primitive_types(self) -> KernelPrimitiveTypeRoles {
        self.primitive_types
    }

    /// Returns the complete source-backed intrinsic declaration registry.
    pub fn intrinsic_declarations(self) -> KernelIntrinsicDeclarations {
        self.intrinsic_declarations
    }
}

/// One primitive claim whose role, kind, and name have all been validated.
#[derive(Clone, Copy)]
pub(crate) struct ValidatedKernelTypeClaim<'syntax> {
    declaration: &'syntax KernelDeclarationSyntax,
    type_declaration: &'syntax KernelTypeDeclarationSyntax,
}

/// One callable claim whose role, kind, name, arity, and labels are valid.
#[derive(Clone, Copy)]
pub(crate) struct ValidatedKernelIntrinsicClaim<'syntax> {
    declaration: &'syntax KernelDeclarationSyntax,
    function_declaration: &'syntax KernelFunctionDeclarationSyntax,
}

impl<'syntax> ValidatedKernelIntrinsicClaim<'syntax> {
    /// Returns the complete trusted declaration occurrence.
    pub(crate) fn declaration(self) -> &'syntax KernelDeclarationSyntax {
        self.declaration
    }

    /// Returns the bodyless callable syntax whose types await semantic checking.
    pub(crate) fn function_declaration(self) -> &'syntax KernelFunctionDeclarationSyntax {
        self.function_declaration
    }
}

impl<'syntax> ValidatedKernelTypeClaim<'syntax> {
    pub(crate) fn declaration(self) -> &'syntax KernelDeclarationSyntax {
        self.declaration
    }

    pub(crate) fn type_declaration(self) -> &'syntax KernelTypeDeclarationSyntax {
        self.type_declaration
    }
}

/// A complete kernel syntax inventory validated before semantic state exists.
pub(crate) struct ValidatedKernelSyntax<'syntax> {
    component_span: Span,
    primitive_claims: [ValidatedKernelTypeClaim<'syntax>; KernelPrimitiveTypeRole::ALL.len()],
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
        [Option<ValidatedKernelTypeClaim<'syntax>>; KernelPrimitiveTypeRole::ALL.len()],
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
    pub(crate) fn claim(&self, role: KernelPrimitiveTypeRole) -> ValidatedKernelTypeClaim<'syntax> {
        self.primitive_claims[role.ordinal()]
    }

    /// Returns the structurally validated written claim for one intrinsic.
    pub(crate) fn intrinsic_claim(
        &self,
        intrinsic: KernelIntrinsic,
    ) -> ValidatedKernelIntrinsicClaim<'syntax> {
        self.intrinsic_claims[intrinsic.ordinal()]
    }
}

impl<'syntax> KernelSyntaxValidator<'syntax> {
    fn new() -> Self {
        Self {
            claimed_primitive_roles: [None; KernelPrimitiveTypeRole::ALL.len()],
            valid_primitive_claims: [None; KernelPrimitiveTypeRole::ALL.len()],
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
        self.validate_type_claim(role, kernel, role_span);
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
    fn validate_type_claim(
        &mut self,
        role: KernelPrimitiveTypeRole,
        kernel: &'syntax KernelDeclarationSyntax,
        role_span: Span,
    ) {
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
                        role.role_name()
                    ),
                    Label::new(
                        kind_span,
                        format!("declare this role with `type {};`", role.declaration_name()),
                    ),
                )
                .with_secondary_label(Label::new(
                    role_span,
                    "this primitive role requires `type` syntax",
                )),
            );
            return;
        };
        if type_declaration.name().text() != role.declaration_name() {
            self.diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "compiler-kernel role `{}` must declare `{}`",
                        role.role_name(),
                        role.declaration_name()
                    ),
                    Label::new(
                        type_declaration.name().span(),
                        format!("expected `{}` for this role", role.declaration_name()),
                    ),
                )
                .with_secondary_label(Label::new(
                    role_span,
                    "this role fixes the primitive declaration name",
                )),
            );
            return;
        }

        self.valid_primitive_claims[role.ordinal()] = Some(ValidatedKernelTypeClaim {
            declaration: kernel,
            type_declaration,
        });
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
        let [Some(widen), Some(add), Some(subtract), Some(multiply), Some(less_than)] =
            self.valid_intrinsic_claims
        else {
            unreachable!("diagnostic-free kernel validation completed every intrinsic role")
        };
        Ok(ValidatedKernelSyntax {
            component_span,
            primitive_claims: [type_type, unit_type, bool_type, int_type, int32_type],
            intrinsic_claims: [widen, add, subtract, multiply, less_than],
        })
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
    /// Exhaustively lists the current runtime-kernel callable inventory.
    ///
    pub const ALL: &'static [Self] = &[
        Self::WidenInt32ToInt,
        Self::CheckedAddInt32,
        Self::CheckedSubtractInt32,
        Self::CheckedMultiplyInt32,
        Self::SignedLessThanInt32,
    ];

    /// Returns the exact spelling accepted inside `kernel(role)`.
    pub const fn role_name(self) -> &'static str {
        match self {
            Self::WidenInt32ToInt => "widen_int32_to_int",
            Self::CheckedAddInt32 => "checked_add_int32",
            Self::CheckedSubtractInt32 => "checked_subtract_int32",
            Self::CheckedMultiplyInt32 => "checked_multiply_int32",
            Self::SignedLessThanInt32 => "signed_less_than_int32",
        }
    }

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
            Self::WidenInt32ToInt => KernelIntrinsicSignature::new(
                WIDEN_INT32_TO_INT_PARAMETERS,
                KernelPrimitiveTypeRole::Int,
            ),
            Self::CheckedAddInt32 | Self::CheckedSubtractInt32 | Self::CheckedMultiplyInt32 => {
                KernelIntrinsicSignature::new(
                    INT32_BINARY_PARAMETERS,
                    KernelPrimitiveTypeRole::Int32,
                )
            }
            Self::SignedLessThanInt32 => KernelIntrinsicSignature::new(
                INT32_BINARY_PARAMETERS,
                KernelPrimitiveTypeRole::Bool,
            ),
        }
    }

    pub(crate) const fn ordinal(self) -> usize {
        match self {
            Self::WidenInt32ToInt => 0,
            Self::CheckedAddInt32 => 1,
            Self::CheckedSubtractInt32 => 2,
            Self::CheckedMultiplyInt32 => 3,
            Self::SignedLessThanInt32 => 4,
        }
    }

    fn from_role_name(name: &str) -> Option<Self> {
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
///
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

/// One owner-qualified compiler-kernel callable signature.
///
/// Unlike the program-independent [`KernelIntrinsicSignature`], this
/// representation can hold either a written signature resolved through one
/// program's kernel scope or the static contract instantiated under that same
/// owner. Declaration content retains the former only after those independent
/// values compare equal.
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

impl TypeStore {
    /// Instantiates the independent intrinsic contract under this owner.
    pub fn instantiate_kernel_intrinsic_signature(
        &self,
        signature: KernelIntrinsicSignature,
    ) -> CheckedKernelIntrinsicSignature {
        CheckedKernelIntrinsicSignature {
            parameters: signature
                .parameters()
                .iter()
                .copied()
                .map(|parameter| {
                    CheckedKernelIntrinsicParameter::new(
                        parameter.external_label().map(str::to_owned),
                        parameter.type_role().checked_type(self),
                    )
                })
                .collect(),
            return_type: signature.return_type_role().checked_type(self),
        }
    }
}
