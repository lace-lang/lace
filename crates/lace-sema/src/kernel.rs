//! Trusted source bindings and irreducible contracts for the compiler kernel.
//!
//! The compiler supplies one separately typed syntax input whose five primitive
//! declarations are validated and bound to canonical program-owned type terms.
//! Exact syntax identity and spans survive in the ordinary declaration graph;
//! a copied spelling in user or prelude source grants no authority. Kernel
//! callables remain a deliberately conspicuous transitional bridge until their
//! declarations become source-backed: each intrinsic identity owns one static
//! signature over built-in descriptors, which a `TypeStore` instantiates only
//! after those descriptors acquire the checked program's owner.
//!

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{
    DeclarationSyntax, KernelDeclarationKindSyntax, KernelDeclarationSyntax,
    KernelTypeDeclarationSyntax, ModuleSyntax,
};

use crate::{BuiltinType, CheckedTypeTerm, DeclRef, ScopeID, SemanticError, TypeStore};

/// Stable diagnostic filename assigned to the compiler's embedded kernel source.
pub const EMBEDDED_KERNEL_SOURCE_NAME: &str = "<lace-kernel>";

/// Lace source that names the compiler's primitive type bindings.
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
/// Construction is atomic: this product exists only after all primitive claims
/// have been validated and bound. Transitional intrinsic callables inhabit the
/// same lexical scope but intentionally remain outside this source-backed
/// registry until their declarations are implemented by the next epoch issue.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckedKernel {
    component_span: Span,
    declaration_scope: ScopeID,
    primitive_types: KernelPrimitiveTypeRoles,
}

impl CheckedKernel {
    pub(crate) fn new(
        component_span: Span,
        declaration_scope: ScopeID,
        primitive_types: KernelPrimitiveTypeRoles,
    ) -> Self {
        Self {
            component_span,
            declaration_scope,
            primitive_types,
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
}

/// One primitive claim whose role, kind, and name have all been validated.
#[derive(Clone, Copy)]
pub(crate) struct ValidatedKernelTypeClaim<'syntax> {
    declaration: &'syntax KernelDeclarationSyntax,
    type_declaration: &'syntax KernelTypeDeclarationSyntax,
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
    claims: [ValidatedKernelTypeClaim<'syntax>; KernelPrimitiveTypeRole::ALL.len()],
}

/// Mutable inventory used only while validating one trusted kernel component.
///
/// Claimed roles and fully valid claims are deliberately separate. A malformed
/// known claim occupies its role for duplicate and missing-role purposes, but
/// cannot enter the product published after diagnostics are checked.
struct KernelSyntaxValidator<'syntax> {
    claimed_roles: [Option<Span>; KernelPrimitiveTypeRole::ALL.len()],
    valid_claims: [Option<ValidatedKernelTypeClaim<'syntax>>; KernelPrimitiveTypeRole::ALL.len()],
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
        self.claims[role.ordinal()]
    }
}

impl<'syntax> KernelSyntaxValidator<'syntax> {
    fn new() -> Self {
        Self {
            claimed_roles: [None; KernelPrimitiveTypeRole::ALL.len()],
            valid_claims: [None; KernelPrimitiveTypeRole::ALL.len()],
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
        let Some(role) = KernelPrimitiveTypeRole::from_role_name(role_token.text()) else {
            self.diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!("unknown compiler-kernel role `{}`", role_token.text()),
                Label::new(
                    role_token.span(),
                    "this role is not recognized by the compiler",
                ),
            ));
            return;
        };

        let ordinal = role.ordinal();
        if let Some(first_role_span) = self.claimed_roles[ordinal] {
            self.diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!("duplicate compiler-kernel role `{}`", role.role_name()),
                    Label::new(role_token.span(), "this role was already claimed"),
                )
                .with_secondary_label(Label::new(
                    first_role_span,
                    "the first claim for this role is here",
                )),
            );
            return;
        }
        self.claimed_roles[ordinal] = Some(role_token.span());
        self.validate_type_claim(role, kernel, role_token.span());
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

        self.valid_claims[role.ordinal()] = Some(ValidatedKernelTypeClaim {
            declaration: kernel,
            type_declaration,
        });
    }

    /// Adds stable missing-role diagnostics, then publishes only a full product.
    fn finish(
        mut self,
        component_span: Span,
    ) -> Result<ValidatedKernelSyntax<'syntax>, SemanticError> {
        for role in KernelPrimitiveTypeRole::ALL.iter().copied() {
            if self.claimed_roles[role.ordinal()].is_none() {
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

        if !self.diagnostics.is_empty() {
            return Err(SemanticError {
                diagnostics: self.diagnostics,
            });
        }

        let [Some(type_type), Some(unit_type), Some(bool_type), Some(int_type), Some(int32_type)] =
            self.valid_claims
        else {
            unreachable!("diagnostic-free kernel validation completed every primitive role")
        };
        Ok(ValidatedKernelSyntax {
            component_span,
            claims: [type_type, unit_type, bool_type, int_type, int32_type],
        })
    }
}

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
        CheckedKernelIntrinsicSignature {
            parameter_types: signature
                .parameter_types()
                .iter()
                .copied()
                .map(|type_| self.checked_builtin_type(type_))
                .collect(),
            return_type: self.checked_builtin_type(signature.return_type()),
        }
    }
}
