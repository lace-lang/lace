//! Authentication and checked identity for compiler-known Core types.
//!
//! Core remains ordinary Lace source, but a small number of its declarations
//! need compiler-known meaning that cannot be derived from ordinary source
//! declarations. A parsed `core(role)` prefix is deliberately insufficient:
//! any source can copy those tokens. This module combines the exact claim with
//! the compiler-selected [`EnvironmentModuleRole::Core`] component and that
//! component's preallocated [`ModuleID`] before declaration indexing may mint a
//! privileged identity.
//!
//! The registry distinguishes the fixed-array constructor from the ordinary
//! Byte and String values. `Array` receives structural-family meaning; `Byte`
//! receives one target-independent scalar identity; and `String` receives one
//! permanent copyable text identity whose initial operations remain a strict
//! subset. None of these roles chooses physical representation here.

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{CoreFunctionDeclarationSyntax, CoreTypeDeclarationSyntax, DeclarationSyntax};

use crate::kernel::KernelPrimitiveTypeDeclarations;
use crate::modules::{EnvironmentModuleRole, EnvironmentModuleSyntaxInput, SemanticModuleLayout};
use crate::{
    CallableSignature, DeclRef, KernelPrimitiveTypeRole, ModuleID, ScalarBoundaryOperation,
    ScalarBoundaryOperationID, SemanticProgramID,
};

/// Closed compiler meaning of an authenticated Core structural type family.
///
/// This enum is intentionally separate from both nominal declaration kinds and
/// kernel structural families. Core supplies ordinary source vocabulary, while
/// this value is the semantic role that exact source was authenticated to fill.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CoreStructuralType {
    /// The `Core.Array<N, T>` fixed-array family.
    Array,
}

/// Closed compiler meaning of an authenticated ordinary Core scalar.
///
/// A scalar role is distinct from a target carrier: it supplies language value
/// identity without C ABI evidence, target-selected width, or foreign-object
/// admission.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CoreScalarType {
    /// The target-independent `Core.Byte` octet.
    Byte,
}

impl CoreScalarType {
    /// Returns the exact role spelling admitted in compiler-distributed Core source.
    pub const fn role_name(self) -> &'static str {
        match self {
            Self::Byte => "byte_type",
        }
    }

    /// Returns the declaration name required by this role.
    pub const fn declaration_name(self) -> &'static str {
        match self {
            Self::Byte => "Byte",
        }
    }
}

impl CoreStructuralType {
    /// Returns the exact role spelling admitted in compiler-distributed Core source.
    pub const fn role_name(self) -> &'static str {
        match self {
            Self::Array => "array_type",
        }
    }

    /// Returns the declaration name required by this role.
    pub const fn declaration_name(self) -> &'static str {
        match self {
            Self::Array => "Array",
        }
    }
}

/// Exact program-owned identity of the authenticated Core array constructor.
///
/// The private constructor ensures that neither a same-named ordinary generic
/// nor a copied `core(array_type)` claim can manufacture this identity. The
/// retained declaration is the generic binding exposed by both qualified Core
/// lookup and the automatic-policy projection into the primary root.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct CoreArrayConstructorID(DeclRef);

impl CoreArrayConstructorID {
    pub(crate) fn new(declaration: DeclRef) -> Self {
        Self(declaration)
    }

    /// Returns the exact authenticated generic declaration.
    pub fn declaration(self) -> DeclRef {
        self.0
    }

    /// Returns whether this identity belongs to one semantic program revision.
    pub(crate) fn belongs_to_program(self, program: SemanticProgramID) -> bool {
        self.0.belongs_to_program(program)
    }
}

/// Checked source and binder evidence for `Core.Array`.
///
/// Effective parameter classifiers are intentionally not copied here. The
/// source contract requires `N: Int` and admits either ordinary omitted-`Type`
/// sugar or the exact `T: Type` spelling for the element parameter. Later
/// generic-signature checking remains the authority for normalized classifier
/// terms.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedCoreArrayConstructor {
    id: CoreArrayConstructorID,
    module: ModuleID,
    name_span: Span,
    count_parameter_name: Box<str>,
    count_parameter_span: Span,
    count_annotation_span: Span,
    element_parameter_name: Box<str>,
    element_parameter_span: Span,
}

/// Checked source and canonical type evidence for `Core.Byte`.
///
/// The declaration reference authenticates qualified and bare lookup. The
/// checked term is the single program-owned semantic identity those spellings
/// denote; it deliberately carries no target or foreign representation fact.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedCoreByteType {
    declaration: DeclRef,
    checked_type: crate::CheckedTypeTerm,
    module: ModuleID,
    name_span: Span,
}

/// Checked source and canonical type evidence for `Core.String`.
///
/// The identity promises ordinary copyable String value semantics, not a
/// static-storage address, C-string terminator, dynamic allocation strategy, or
/// the deferred full Unicode operation set.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedCoreStringType {
    declaration: DeclRef,
    checked_type: crate::CheckedTypeTerm,
    module: ModuleID,
    name_span: Span,
}

impl CheckedCoreStringType {
    pub(crate) fn from_validated(
        declaration: DeclRef,
        checked_type: crate::CheckedTypeTerm,
        claim: AuthenticatedCoreStringClaim<'_>,
    ) -> Self {
        Self {
            declaration,
            checked_type,
            module: claim.module(),
            name_span: claim.declaration().type_claim().name().span(),
        }
    }

    /// Returns the exact authenticated declaration selected by lookup.
    pub const fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the permanent canonical ordinary String type.
    pub const fn checked_type(&self) -> crate::CheckedTypeTerm {
        self.checked_type
    }

    /// Returns the exact compiler-selected Core module that owns the claim.
    pub const fn module(&self) -> ModuleID {
        self.module
    }

    /// Returns the source span of the required `String` name.
    pub const fn name_span(&self) -> Span {
        self.name_span
    }
}

impl CheckedCoreByteType {
    pub(crate) fn from_validated(
        declaration: DeclRef,
        checked_type: crate::CheckedTypeTerm,
        claim: AuthenticatedCoreByteClaim<'_>,
    ) -> Self {
        Self {
            declaration,
            checked_type,
            module: claim.module(),
            name_span: claim.declaration().type_claim().name().span(),
        }
    }

    /// Returns the exact authenticated declaration selected by lookup.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the canonical ordinary Byte type.
    pub fn checked_type(&self) -> crate::CheckedTypeTerm {
        self.checked_type
    }

    /// Returns the exact compiler-selected Core module that owns the claim.
    pub fn module(&self) -> ModuleID {
        self.module
    }

    /// Returns the source span of the required `Byte` name.
    pub fn name_span(&self) -> Span {
        self.name_span
    }
}

impl CheckedCoreArrayConstructor {
    pub(crate) fn from_validated(
        id: CoreArrayConstructorID,
        claim: AuthenticatedCoreArrayClaim<'_>,
    ) -> Self {
        let parameters = claim
            .declaration()
            .type_claim()
            .generic_parameters()
            .expect("a validated array claim retains its generic binder")
            .parameters();
        let count_annotation = parameters[0]
            .annotation()
            .expect("a validated array count retains its written classifier");
        Self {
            id,
            module: claim.module(),
            name_span: claim.declaration().type_claim().name().span(),
            count_parameter_name: parameters[0].name().text().into(),
            count_parameter_span: parameters[0].span(),
            count_annotation_span: count_annotation.span(),
            element_parameter_name: parameters[1].name().text().into(),
            element_parameter_span: parameters[1].span(),
        }
    }

    /// Returns the authenticated program-owned constructor identity.
    pub fn id(&self) -> CoreArrayConstructorID {
        self.id
    }

    /// Returns the declaration selected by qualified and projected lookup.
    pub fn declaration(&self) -> DeclRef {
        self.id.declaration()
    }

    /// Returns the closed structural role carried by this entry.
    pub const fn structural_type(&self) -> CoreStructuralType {
        CoreStructuralType::Array
    }

    /// Returns the exact compiler-selected Core module that owns the claim.
    pub fn module(&self) -> ModuleID {
        self.module
    }

    /// Returns the source span of the required `Array` name.
    pub fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the two source binder names in telescope order.
    pub fn parameter_names(&self) -> [&str; 2] {
        [&self.count_parameter_name, &self.element_parameter_name]
    }

    /// Returns the source span of the `N` binder.
    pub fn count_parameter_span(&self) -> Span {
        self.count_parameter_span
    }

    /// Returns the written `N: Int` annotation span.
    pub fn count_annotation_span(&self) -> Span {
        self.count_annotation_span
    }

    /// Returns the source span of the Type-classified `T` binder.
    pub fn element_parameter_span(&self) -> Span {
        self.element_parameter_span
    }
}

/// Complete authenticated compiler-known Core type knowledge for one program.
///
/// Absence is valid only when the Core component is not activated. An activated
/// Core component must contribute exactly one valid Array role and one valid
/// Byte role before a [`crate::CheckedProgram`] can publish this registry.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedCoreRegistry {
    array_constructor: Option<CheckedCoreArrayConstructor>,
    byte_type: Option<CheckedCoreByteType>,
    string_type: Option<CheckedCoreStringType>,
}

impl CheckedCoreRegistry {
    pub(crate) fn empty() -> Self {
        Self {
            array_constructor: None,
            byte_type: None,
            string_type: None,
        }
    }

    pub(crate) fn insert_array(&mut self, constructor: CheckedCoreArrayConstructor) {
        assert!(
            self.array_constructor.replace(constructor).is_none(),
            "one authenticated Core array constructor is published once",
        );
    }

    pub(crate) fn insert_byte(&mut self, byte_type: CheckedCoreByteType) {
        assert!(
            self.byte_type.replace(byte_type).is_none(),
            "one authenticated Core Byte type is published once",
        );
    }

    pub(crate) fn insert_string(&mut self, string_type: CheckedCoreStringType) {
        assert!(
            self.string_type.replace(string_type).is_none(),
            "one authenticated Core String type is published once",
        );
    }

    pub(crate) fn assert_complete_for_activated_roles(
        &self,
        activated_roles: impl IntoIterator<Item = EnvironmentModuleRole>,
    ) {
        let core_is_activated = activated_roles
            .into_iter()
            .any(|role| role == EnvironmentModuleRole::Core);
        assert_eq!(
            self.array_constructor.is_some(),
            core_is_activated,
            "the checked Core registry must be complete exactly when Core is activated",
        );
        assert_eq!(
            self.byte_type.is_some(),
            core_is_activated,
            "the checked Core Byte registry must be complete exactly when Core is activated",
        );
        assert_eq!(
            self.string_type.is_some(),
            core_is_activated,
            "the checked Core String registry must be complete exactly when Core is activated",
        );
    }

    /// Returns the authenticated array constructor when Core is activated.
    pub fn array_constructor(&self) -> Option<&CheckedCoreArrayConstructor> {
        self.array_constructor.as_ref()
    }

    /// Returns the authenticated Byte type when Core is activated.
    pub fn byte_type(&self) -> Option<&CheckedCoreByteType> {
        self.byte_type.as_ref()
    }

    /// Returns the permanent authenticated String type when Core is activated.
    pub fn string_type(&self) -> Option<&CheckedCoreStringType> {
        self.string_type.as_ref()
    }
}

/// Structurally valid Core claims reserved before ordinary indexing.
///
/// Both roles are optional only when Core itself is absent. Validation emits a
/// missing-role diagnostic before this bundle can be published for an
/// activated component.
pub(crate) struct StructurallyValidatedCoreClaims<'syntax> {
    array: StructurallyValidatedCoreArrayClaim<'syntax>,
    byte: StructurallyValidatedCoreByteClaim<'syntax>,
    string: StructurallyValidatedCoreStringClaim<'syntax>,
}

impl<'syntax> StructurallyValidatedCoreClaims<'syntax> {
    pub(crate) fn array(&self) -> StructurallyValidatedCoreArrayClaim<'syntax> {
        self.array
    }

    pub(crate) fn byte(&self) -> StructurallyValidatedCoreByteClaim<'syntax> {
        self.byte
    }

    pub(crate) fn string(&self) -> StructurallyValidatedCoreStringClaim<'syntax> {
        self.string
    }
}

/// A source claim authorized for the dedicated declaration-binding seam.
///
/// Construction is private to [`validate_core_type_claims`], which
/// proves exact component identity, role, name, arity, binder names, and
/// classifier presence before returning this provisional capability. Exact
/// classifier identity still requires ordinary lookup against the checked
/// kernel before declaration binding.
#[derive(Clone, Copy)]
pub(crate) struct StructurallyValidatedCoreArrayClaim<'syntax> {
    module: ModuleID,
    code_block_index: usize,
    declaration: &'syntax CoreTypeDeclarationSyntax,
}

/// A source-shaped Byte claim whose role, name, shape, and Core provenance hold.
#[derive(Clone, Copy)]
pub(crate) struct StructurallyValidatedCoreByteClaim<'syntax> {
    module: ModuleID,
    code_block_index: usize,
    declaration: &'syntax CoreTypeDeclarationSyntax,
}

/// A source-shaped String claim whose role, name, shape, and Core provenance hold.
#[derive(Clone, Copy)]
pub(crate) struct StructurallyValidatedCoreStringClaim<'syntax> {
    module: ModuleID,
    code_block_index: usize,
    declaration: &'syntax CoreTypeDeclarationSyntax,
}

impl<'syntax> StructurallyValidatedCoreByteClaim<'syntax> {
    pub(crate) fn module(self) -> ModuleID {
        self.module
    }

    pub(crate) fn code_block_index(self) -> usize {
        self.code_block_index
    }

    pub(crate) fn declaration(self) -> &'syntax CoreTypeDeclarationSyntax {
        self.declaration
    }

    pub(crate) fn authenticate(self) -> AuthenticatedCoreByteClaim<'syntax> {
        AuthenticatedCoreByteClaim { validated: self }
    }
}

impl<'syntax> StructurallyValidatedCoreStringClaim<'syntax> {
    pub(crate) fn module(self) -> ModuleID {
        self.module
    }

    pub(crate) fn code_block_index(self) -> usize {
        self.code_block_index
    }

    pub(crate) fn declaration(self) -> &'syntax CoreTypeDeclarationSyntax {
        self.declaration
    }

    pub(crate) fn authenticate(self) -> AuthenticatedCoreStringClaim<'syntax> {
        AuthenticatedCoreStringClaim { validated: self }
    }
}

impl<'syntax> StructurallyValidatedCoreArrayClaim<'syntax> {
    pub(crate) fn module(self) -> ModuleID {
        self.module
    }

    pub(crate) fn code_block_index(self) -> usize {
        self.code_block_index
    }

    pub(crate) fn declaration(self) -> &'syntax CoreTypeDeclarationSyntax {
        self.declaration
    }

    pub(crate) fn parameters(self) -> &'syntax [lace_syntax::GenericParameterSyntax] {
        self.declaration
            .type_claim()
            .generic_parameters()
            .expect("a structurally valid array claim retains its binder")
            .parameters()
    }

    /// Proves both effective classifiers against exact kernel declarations.
    ///
    /// `None` authenticates `T` only when its annotation is omitted, because
    /// that source form has the ordinary implicit-`Type` meaning. A written
    /// annotation for either parameter must resolve to the corresponding
    /// kernel declaration; a copied spelling or unrelated alias cannot grant
    /// the claim authority.
    pub(crate) fn authenticate_classifiers(
        self,
        resolved_count_classifier: Option<DeclRef>,
        resolved_element_classifier: Option<DeclRef>,
        kernel: KernelPrimitiveTypeDeclarations,
    ) -> Option<AuthenticatedCoreArrayClaim<'syntax>> {
        let parameters = self.parameters();
        let count_is_exact = parameters[0].annotation().is_some()
            && resolved_count_classifier == Some(kernel.declaration(KernelPrimitiveTypeRole::Int));
        let element_is_exact = match (parameters[1].annotation(), resolved_element_classifier) {
            (None, None) => true,
            (Some(_), Some(actual)) => actual == kernel.declaration(KernelPrimitiveTypeRole::Type),
            (None, Some(_)) | (Some(_), None) => false,
        };
        (count_is_exact && element_is_exact)
            .then_some(AuthenticatedCoreArrayClaim { validated: self })
    }
}

/// A complete Core array claim authorized for declaration binding.
///
/// This wrapper has no general constructor. It exists only after provenance,
/// structure, and both kernel-classifier identities have been proven.
#[derive(Clone, Copy)]
pub(crate) struct AuthenticatedCoreArrayClaim<'syntax> {
    validated: StructurallyValidatedCoreArrayClaim<'syntax>,
}

/// A complete Core Byte claim authorized for declaration binding.
#[derive(Clone, Copy)]
pub(crate) struct AuthenticatedCoreByteClaim<'syntax> {
    validated: StructurallyValidatedCoreByteClaim<'syntax>,
}

/// A complete Core String claim authorized for declaration binding.
#[derive(Clone, Copy)]
pub(crate) struct AuthenticatedCoreStringClaim<'syntax> {
    validated: StructurallyValidatedCoreStringClaim<'syntax>,
}

impl<'syntax> AuthenticatedCoreByteClaim<'syntax> {
    pub(crate) fn module(self) -> ModuleID {
        self.validated.module()
    }

    pub(crate) fn code_block_index(self) -> usize {
        self.validated.code_block_index()
    }

    pub(crate) fn declaration(self) -> &'syntax CoreTypeDeclarationSyntax {
        self.validated.declaration()
    }
}

impl<'syntax> AuthenticatedCoreStringClaim<'syntax> {
    pub(crate) fn module(self) -> ModuleID {
        self.validated.module()
    }

    pub(crate) fn code_block_index(self) -> usize {
        self.validated.code_block_index()
    }

    pub(crate) fn declaration(self) -> &'syntax CoreTypeDeclarationSyntax {
        self.validated.declaration()
    }
}

impl<'syntax> AuthenticatedCoreArrayClaim<'syntax> {
    pub(crate) fn module(self) -> ModuleID {
        self.validated.module()
    }

    pub(crate) fn code_block_index(self) -> usize {
        self.validated.code_block_index()
    }

    pub(crate) fn declaration(self) -> &'syntax CoreTypeDeclarationSyntax {
        self.validated.declaration()
    }
}

// ## Bodyless Scalar Operations
//
// Core's scalar-boundary operations remain ordinary source-visible
// callables, but ordinary Lace cannot provide their low-level bodies without
// first acquiring the conversion machinery they define. Structural validation
// reserves exact bodyless claims from the selected Core component. Canonical
// type checking then closes the signature before declaration binding can mint
// a scalar-boundary operation identity.

/// Source and provenance shared by every structurally admitted Core function.
///
/// This record deliberately knows nothing about scalar conversions. New Core
/// facility families can validate their own role, name, and surface contract,
/// then reuse this capability as the sole path to canonical signature sealing.
#[derive(Clone, Copy)]
pub(crate) struct StructurallyValidatedCoreFunctionClaim<'syntax> {
    module: ModuleID,
    code_block_index: usize,
    declaration: &'syntax CoreFunctionDeclarationSyntax,
}

impl<'syntax> StructurallyValidatedCoreFunctionClaim<'syntax> {
    pub(crate) fn new(
        module: ModuleID,
        code_block_index: usize,
        declaration: &'syntax CoreFunctionDeclarationSyntax,
    ) -> Self {
        Self {
            module,
            code_block_index,
            declaration,
        }
    }

    pub(crate) fn module(self) -> ModuleID {
        self.module
    }

    pub(crate) fn code_block_index(self) -> usize {
        self.code_block_index
    }

    pub(crate) fn declaration(self) -> &'syntax CoreFunctionDeclarationSyntax {
        self.declaration
    }

    /// Seals canonical signature evidence after family-specific checking.
    pub(crate) fn authenticate_signature(
        self,
        signature: CallableSignature,
    ) -> AuthenticatedCoreFunctionClaim<'syntax> {
        AuthenticatedCoreFunctionClaim {
            validated: self,
            signature,
        }
    }
}

/// One provenance-authenticated Core function with canonical callable evidence.
///
/// The content is the reusable seam shared with subsequent Core operation
/// families. It still grants no lowering meaning by itself: a family-specific
/// authenticated wrapper must attach the relevant closed operation identity
/// before binding.
#[derive(Clone)]
pub(crate) struct AuthenticatedCoreFunctionClaim<'syntax> {
    validated: StructurallyValidatedCoreFunctionClaim<'syntax>,
    signature: CallableSignature,
}

impl<'syntax> AuthenticatedCoreFunctionClaim<'syntax> {
    pub(crate) fn module(&self) -> ModuleID {
        self.validated.module()
    }

    pub(crate) fn code_block_index(&self) -> usize {
        self.validated.code_block_index()
    }

    pub(crate) fn declaration(&self) -> &'syntax CoreFunctionDeclarationSyntax {
        self.validated.declaration()
    }

    pub(crate) fn signature(&self) -> &CallableSignature {
        &self.signature
    }
}

/// A scalar role paired with the reusable structural Core-function claim.
#[derive(Clone, Copy)]
pub(crate) struct StructurallyValidatedCoreOperationClaim<'syntax> {
    operation: ScalarBoundaryOperation,
    function: StructurallyValidatedCoreFunctionClaim<'syntax>,
}

impl<'syntax> StructurallyValidatedCoreOperationClaim<'syntax> {
    pub(crate) fn operation(self) -> ScalarBoundaryOperation {
        self.operation
    }

    pub(crate) fn module(self) -> ModuleID {
        self.function.module()
    }

    pub(crate) fn declaration(self) -> &'syntax CoreFunctionDeclarationSyntax {
        self.function.declaration()
    }

    /// Attaches scalar meaning only after the generic Core signature is sealed.
    pub(crate) fn authenticate_signature(
        self,
        signature: CallableSignature,
    ) -> AuthenticatedCoreOperationClaim<'syntax> {
        AuthenticatedCoreOperationClaim {
            operation: self.operation,
            function: self.function.authenticate_signature(signature),
        }
    }
}

/// A complete Core scalar-boundary capability authorized for binding.
#[derive(Clone)]
pub(crate) struct AuthenticatedCoreOperationClaim<'syntax> {
    operation: ScalarBoundaryOperation,
    function: AuthenticatedCoreFunctionClaim<'syntax>,
}

impl<'syntax> AuthenticatedCoreOperationClaim<'syntax> {
    pub(crate) fn operation(&self) -> ScalarBoundaryOperation {
        self.operation
    }

    pub(crate) fn module(&self) -> ModuleID {
        self.function.module()
    }

    pub(crate) fn code_block_index(&self) -> usize {
        self.function.code_block_index()
    }

    pub(crate) fn declaration(&self) -> &'syntax CoreFunctionDeclarationSyntax {
        self.function.declaration()
    }

    pub(crate) fn signature(&self) -> &CallableSignature {
        self.function.signature()
    }

    pub(crate) fn operation_id(&self, declaration: DeclRef) -> ScalarBoundaryOperationID {
        ScalarBoundaryOperationID::new(self.operation(), declaration)
    }
}

/// Collects provenance-authenticated bodyless Core functions without assigning meaning.
///
/// This pass deliberately does not classify role names. Scalar conversions,
/// String observations, and future closed compiler-operation families own
/// separate dispatch and shape validation. Keeping collection neutral avoids
/// making the first family to use `core(role) func` the accidental authority
/// over every later family.
pub(crate) fn collect_core_function_claims<'syntax>(
    environment_modules: &'syntax [EnvironmentModuleSyntaxInput<'syntax>],
    module_layout: &SemanticModuleLayout,
) -> Vec<StructurallyValidatedCoreFunctionClaim<'syntax>> {
    let Some(environment) = environment_modules
        .iter()
        .find(|module| module.role() == EnvironmentModuleRole::Core)
    else {
        return Vec::new();
    };
    let module = module_layout
        .environment_id(EnvironmentModuleRole::Core)
        .expect("an activated Core component has one preallocated module identity");
    environment
        .module()
        .chunks()
        .iter()
        .flat_map(|chunk| {
            chunk
                .module()
                .declarations()
                .iter()
                .filter_map(move |declaration| {
                    let DeclarationSyntax::CoreFunction(declaration) = declaration else {
                        return None;
                    };
                    Some(StructurallyValidatedCoreFunctionClaim::new(
                        module,
                        chunk.code_block_index(),
                        declaration,
                    ))
                })
        })
        .collect()
}

/// Claims the scalar subset of collected Core functions and validates its shape.
///
/// The returned remainder is intentional dispatcher input, not an error. The
/// semantic driver offers it to every other closed Core-operation family
/// before diagnosing a genuinely unknown role.
pub(crate) fn validate_core_scalar_boundary_claims<'syntax>(
    environment_modules: &'syntax [EnvironmentModuleSyntaxInput<'syntax>],
    functions: Vec<StructurallyValidatedCoreFunctionClaim<'syntax>>,
) -> (
    Vec<StructurallyValidatedCoreOperationClaim<'syntax>>,
    Vec<StructurallyValidatedCoreFunctionClaim<'syntax>>,
    Vec<Diagnostic>,
) {
    let Some(environment) = environment_modules
        .iter()
        .find(|module| module.role() == EnvironmentModuleRole::Core)
    else {
        assert!(functions.is_empty());
        return (Vec::new(), Vec::new(), Vec::new());
    };
    let expected = [
        ScalarBoundaryOperation::CoreInt32FromByte,
        ScalarBoundaryOperation::CoreByteFromInt32,
        ScalarBoundaryOperation::CoreInt32FromLaceInt,
    ];
    let mut seen = std::collections::HashMap::new();
    let mut claims = Vec::new();
    let mut diagnostics = Vec::new();
    let mut result_vocabulary_seen = false;
    let mut integer_conversion_error_seen = false;

    for chunk in environment.module().chunks() {
        for declaration in chunk.module().declarations() {
            if let DeclarationSyntax::Enum(enumeration) = declaration {
                result_vocabulary_seen |= enumeration.name().text() == "Result";
                integer_conversion_error_seen |=
                    enumeration.name().text() == "IntegerConversionError";
            }
        }
    }
    let mut remainder = Vec::new();
    for function in functions {
        let declaration = function.declaration();
        let role_name = declaration.prefix().role().text();
        let Some(operation) =
            ScalarBoundaryOperation::for_role(EnvironmentModuleRole::Core, role_name)
        else {
            remainder.push(function);
            continue;
        };
        if let Some(first) = seen.insert(operation, declaration.span()) {
            diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!("duplicate Core operation role `{role_name}`"),
                    Label::new(declaration.span(), "this role was already claimed"),
                )
                .with_secondary_label(Label::new(first, "the first claim is here")),
            );
            continue;
        }

        let signature = declaration.signature();
        if signature.name().text() != operation.declaration_name() {
            diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!(
                    "Core operation role `{role_name}` must declare `{}`",
                    operation.declaration_name()
                ),
                Label::new(
                    signature.name().span(),
                    format!("expected `{}` for this role", operation.declaration_name()),
                ),
            ));
            continue;
        }
        let parameters = signature.parameters().parameters();
        if parameters.len() != 1 {
            diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!(
                    "Core operation `{}` requires exactly one parameter",
                    operation.qualified_name()
                ),
                Label::new(
                    signature.parameters().span(),
                    "declare one explicitly typed positional parameter",
                ),
            ));
            continue;
        }
        let parameter = &parameters[0];
        if parameter.external_label().is_some() || parameter.type_expression().is_none() {
            diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!(
                    "Core operation `{}` requires one explicitly typed positional parameter",
                    operation.qualified_name()
                ),
                Label::new(
                    parameter.span(),
                    "remove the external label and retain the type annotation",
                ),
            ));
            continue;
        }
        claims.push(StructurallyValidatedCoreOperationClaim {
            operation,
            function,
        });
    }

    let component_span = environment.module().chunks().first().map_or_else(
        || panic!("an activated Core module has at least one chunk"),
        |chunk| chunk.module().span(),
    );
    // Component-contract tests and reduced embeddings may intentionally omit
    // this entire optional facility family. The standard outcome vocabulary
    // or any operation claim activates the family. Authentication requires
    // every operation in an activated family.
    if (result_vocabulary_seen && integer_conversion_error_seen) || !seen.is_empty() {
        for operation in expected {
            if !seen.contains_key(&operation) {
                diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "Core component is missing operation role `{}`",
                        operation.role_name()
                    ),
                    Label::new(
                        component_span,
                        format!(
                            "declare the authenticated bodyless `{}` operation",
                            operation.qualified_name()
                        ),
                    ),
                ));
            }
        }
    }

    (claims, remainder, diagnostics)
}

/// Validates the complete compiler-known Core type inventory without binding it.
///
/// A recognized malformed claim occupies the required role for completeness
/// accounting, avoiding a secondary missing-role cascade. Unknown roles remain
/// errors and do not satisfy `array_type`. The operation is non-publishing:
/// only a wholly diagnostic-free result may cross into declaration indexing.
pub(crate) fn validate_core_type_claims<'syntax>(
    environment_modules: &'syntax [EnvironmentModuleSyntaxInput<'syntax>],
    module_layout: &SemanticModuleLayout,
) -> Result<Option<StructurallyValidatedCoreClaims<'syntax>>, Vec<Diagnostic>> {
    let Some(environment) = environment_modules
        .iter()
        .find(|module| module.role() == EnvironmentModuleRole::Core)
    else {
        return Ok(None);
    };
    let module = module_layout
        .environment_id(EnvironmentModuleRole::Core)
        .expect("an activated Core component has one preallocated module identity");
    let mut first_array_claim_span = None;
    let mut first_byte_claim_span = None;
    let mut first_string_claim_span = None;
    let mut validated_array = None;
    let mut validated_byte = None;
    let mut validated_string = None;
    let mut diagnostics = Vec::new();

    for chunk in environment.module().chunks() {
        for declaration in chunk.module().declarations() {
            let DeclarationSyntax::CoreType(declaration) = declaration else {
                continue;
            };
            let role_name = declaration.prefix().role().text();
            if role_name == CoreStructuralType::Array.role_name() {
                if let Some(first) = first_array_claim_span {
                    diagnostics.push(
                        Diagnostic::new(
                            Severity::Error,
                            "duplicate Core structural type role `array_type`",
                            Label::new(declaration.span(), "this role was already claimed"),
                        )
                        .with_secondary_label(Label::new(first, "the first claim is here")),
                    );
                    continue;
                }
                first_array_claim_span = Some(declaration.span());
                if validate_array_claim_shape(declaration, &mut diagnostics) {
                    validated_array = Some(StructurallyValidatedCoreArrayClaim {
                        module,
                        code_block_index: chunk.code_block_index(),
                        declaration,
                    });
                }
            } else if role_name == CoreScalarType::Byte.role_name() {
                if let Some(first) = first_byte_claim_span {
                    diagnostics.push(
                        Diagnostic::new(
                            Severity::Error,
                            "duplicate Core scalar type role `byte_type`",
                            Label::new(declaration.span(), "this role was already claimed"),
                        )
                        .with_secondary_label(Label::new(first, "the first claim is here")),
                    );
                    continue;
                }
                first_byte_claim_span = Some(declaration.span());
                if validate_byte_claim_shape(declaration, &mut diagnostics) {
                    validated_byte = Some(StructurallyValidatedCoreByteClaim {
                        module,
                        code_block_index: chunk.code_block_index(),
                        declaration,
                    });
                }
            } else if role_name == "string_type" {
                if let Some(first) = first_string_claim_span {
                    diagnostics.push(
                        Diagnostic::new(
                            Severity::Error,
                            "duplicate Core value type role `string_type`",
                            Label::new(declaration.span(), "this role was already claimed"),
                        )
                        .with_secondary_label(Label::new(first, "the first claim is here")),
                    );
                    continue;
                }
                first_string_claim_span = Some(declaration.span());
                if validate_string_claim_shape(declaration, &mut diagnostics) {
                    validated_string = Some(StructurallyValidatedCoreStringClaim {
                        module,
                        code_block_index: chunk.code_block_index(),
                        declaration,
                    });
                }
            } else {
                diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    format!("unknown Core type role `{role_name}`"),
                    Label::new(
                        declaration.prefix().role().span(),
                        "the Core vocabulary admits `array_type`, `byte_type`, and `string_type`",
                    ),
                ));
            }
        }
    }

    let component_span = || {
        environment
            .module()
            .chunks()
            .first()
            .expect("an activated environment module has source syntax")
            .module()
            .span()
    };
    if first_array_claim_span.is_none() {
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "compiler Core component is missing structural type role `array_type`",
            Label::new(
                component_span(),
                "this component must declare `core(array_type) type Array<N: Int, T>;`",
            ),
        ));
    }
    if first_byte_claim_span.is_none() {
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "compiler Core component is missing scalar type role `byte_type`",
            Label::new(
                component_span(),
                "this component must declare `core(byte_type) type Byte;`",
            ),
        ));
    }
    if first_string_claim_span.is_none() {
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "compiler Core component is missing value type role `string_type`",
            Label::new(
                component_span(),
                "this component must declare `core(string_type) type String;`",
            ),
        ));
    }

    if diagnostics.is_empty() {
        Ok(Some(StructurallyValidatedCoreClaims {
            array: validated_array.expect("a diagnostic-free Core has a valid Array claim"),
            byte: validated_byte.expect("a diagnostic-free Core has a valid Byte claim"),
            string: validated_string.expect("a diagnostic-free Core has a valid String claim"),
        }))
    } else {
        Err(diagnostics)
    }
}

/// Validates the source-exact contract owned by the String value role.
fn validate_string_claim_shape(
    declaration: &CoreTypeDeclarationSyntax,
    diagnostics: &mut Vec<Diagnostic>,
) -> bool {
    let mut valid = true;
    let type_claim = declaration.type_claim();
    if type_claim.name().text() != "String" {
        valid = false;
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "Core value type role `string_type` must declare `String`",
            Label::new(type_claim.name().span(), "expected `String` for this role"),
        ));
    }
    if let Some(parameters) = type_claim.generic_parameters() {
        valid = false;
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "Core.String cannot declare generic parameters",
            Label::new(parameters.span(), "remove this generic binder"),
        ));
    }
    valid
}

/// Validates the source-exact contract owned by the Byte scalar role.
fn validate_byte_claim_shape(
    declaration: &CoreTypeDeclarationSyntax,
    diagnostics: &mut Vec<Diagnostic>,
) -> bool {
    let mut valid = true;
    let type_claim = declaration.type_claim();
    if type_claim.name().text() != CoreScalarType::Byte.declaration_name() {
        valid = false;
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "Core scalar type role `byte_type` must declare `Byte`",
            Label::new(type_claim.name().span(), "expected `Byte` for this role"),
        ));
    }
    if let Some(parameters) = type_claim.generic_parameters() {
        valid = false;
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "Core.Byte cannot declare generic parameters",
            Label::new(parameters.span(), "remove this generic binder"),
        ));
    }
    valid
}

/// Validates the source-exact contract owned by the array role.
///
/// This is deliberately stricter than generic-parameter sugar in ordinary
/// declarations: `N` must visibly carry a classifier annotation, while `T` may
/// use ordinary omitted-`Type` sugar. Exact declaration identities denoted by
/// written annotations are deliberately deferred to the second authentication
/// gate, where kernel lookup is available.
fn validate_array_claim_shape(
    declaration: &CoreTypeDeclarationSyntax,
    diagnostics: &mut Vec<Diagnostic>,
) -> bool {
    let mut valid = true;
    let type_claim = declaration.type_claim();
    if type_claim.name().text() != CoreStructuralType::Array.declaration_name() {
        valid = false;
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "Core structural type role `array_type` must declare `Array`",
            Label::new(type_claim.name().span(), "expected `Array` for this role"),
        ));
    }

    let Some(parameters) = type_claim.generic_parameters() else {
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "Core.Array requires exactly two generic parameters",
            Label::new(type_claim.name().span(), "add the binder `<N: Int, T>`"),
        ));
        return false;
    };
    if parameters.parameters().len() != 2 {
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "Core.Array requires exactly two generic parameters",
            Label::new(parameters.span(), "write the exact binder `<N: Int, T>`"),
        ));
        return false;
    }

    let count = &parameters.parameters()[0];
    if count.name().text() != "N" {
        valid = false;
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "Core.Array first parameter must be named `N`",
            Label::new(count.name().span(), "expected the count binder `N`"),
        ));
    }
    if count.annotation().is_none() {
        valid = false;
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "Core.Array `N` requires a written classifier",
            Label::new(count.span(), "write this parameter as `N: Int`"),
        ));
    }

    let element = &parameters.parameters()[1];
    if element.name().text() != "T" {
        valid = false;
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "Core.Array second parameter must be named `T`",
            Label::new(element.name().span(), "expected the element binder `T`"),
        ));
    }
    valid
}
