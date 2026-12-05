//! Program-owned declaration identity, content, and lexical lookup.
//!
//! A declaration's spelling is a lookup key and useful diagnostic text, but it
//! is not the declaration.  This module inventories each declaration into two
//! related identities: a [`DeclBinding`] for the logical declaration, named or
//! anonymous, and one or more [`DeclContent`] layers for what that declaration
//! denotes. A generic declaration has one programmer-visible binding whose
//! generic content wraps the declaration content it parameterizes. Its
//! parameters are separate bindings arranged in persistent prefix scopes, so
//! the frozen inventory records telescope visibility without relying on
//! checking order.
//! A function's runtime parameters are likewise separate bindings, but they
//! share one body scope because they become visible together when checking the
//! function body.
//!
//! Nominal structs and enums each contribute one ordinary type name and an
//! inner type-denoting content layer. Both use the same generic wrapper as
//! other parameterized declarations when a telescope is present. Their
//! declaration-owned members retain indexed syntax provenance, but stay out of
//! lexical declaration scopes: nominal stores give struct fields, enum cases,
//! and enum payload slots owner-qualified identities while preserving their
//! flattened source order.
//!
//! Environment modules add publication policy without adding another lexical
//! namespace. Public-interface and private-implementation chunks contribute to
//! the same root scope, so internal lookup and redeclaration checks see both.
//! Each indexed binding nevertheless retains its source-part role. Qualified
//! lookup across a module boundary projects that shared scope down to exported
//! bindings before overload formation, and the checked module later seals the
//! equivalent public inventory. Source-identity classification is retained as
//! well as binding spans because deferred validators, notably foreign-function
//! checking, may only retain a declaration's source coordinate.
//!
//! The inventory is intentionally not a semantic query engine.  It is frozen
//! before checking and supplies stable keys to the demand-driven facts retained
//! by the adjacent semantic database.
//!

use std::collections::HashMap;
use std::error::Error;
use std::fmt;

use lace_source::{SourceID, Span};
use lace_syntax::{
    AliasDeclarationSyntax, EnumCaseDeclarationSyntax, EnumDeclarationSyntax, ExpressionSyntax,
    FunctionDeclarationSyntax, FunctionRequirementSyntax, GenericParameterClauseSyntax,
    ImplementationDeclarationSyntax, InterfaceDeclarationSyntax, InterfaceRequirementSyntax,
    StoredFieldDeclarationSyntax, StructDeclarationSyntax,
};

use crate::core::{
    AuthenticatedCoreArrayClaim, AuthenticatedCoreByteClaim, AuthenticatedCoreOperationClaim,
    AuthenticatedCoreStringClaim, CoreArrayConstructorID, CoreScalarType, CoreStructuralType,
};
use crate::foreign_functions::{ForeignFunctionID, ValidatedForeignFunctionDraft};
use crate::kernel::{
    CheckedKernelIntrinsicClaim, ValidatedKernelPrimitiveTypeClaim,
    ValidatedKernelStructuralTypeClaim,
};
use crate::modules::{EnvironmentModuleSourcePartRole, SemanticModuleLayout};
use crate::string_literals::{AuthenticatedCoreStringOperationClaim, StringOperationID};
use crate::target_facilities::{
    AuthenticatedForeignByteRegionOperationClaim, AuthenticatedTargetOperationClaim,
    AuthenticatedTargetPointerConstructorClaim, AuthenticatedTargetScalarBoundaryClaim,
    ForeignByteRegionOperationID, ForeignByteRegionTypeID, TargetCarrier,
    TargetPointerConstructorID, ValidatedForeignByteRegionTypeClaim, ValidatedTargetCarrierClaim,
};
use crate::{
    CheckedKernelIntrinsicSignature, CheckedTypeTerm, CompileTimeNormalForm, CompilerOperationID,
    ConformanceEvidence, DeclBindingID, DeclContentID, EnumID, KernelIntrinsic,
    KernelPrimitiveTypeRole, KernelStructuralTypeRole, ModuleID, ScalarBoundaryOperationID,
    ScopeID, SemanticProgramID, StructID, SubstitutionEnvironmentID, SyntaxID, TypeStore,
};

/// Direct source location for an indexed syntax occurrence.
///
/// This coordinate identifies the occurrence itself; it is not a complete
/// literate-expansion provenance chain. Semantic entities contributed through
/// nested scraps retain that additional path in their owning store.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SourceSyntaxOrigin {
    code_block_index: usize,
    span: Span,
}

impl SourceSyntaxOrigin {
    pub(crate) fn new(code_block_index: usize, span: Span) -> Self {
        Self {
            code_block_index,
            span,
        }
    }

    /// Returns the document-local code-block index containing the occurrence.
    pub fn code_block_index(self) -> usize {
        self.code_block_index
    }

    /// Returns the source span covered by the occurrence.
    pub fn span(self) -> Span {
        self.span
    }
}

/// The source-level construct represented by an indexed syntax occurrence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IndexedSyntaxKind {
    /// A trusted compiler-kernel primitive type declaration occurrence.
    KernelPrimitiveTypeDeclaration,
    /// A trusted compiler-kernel structural type-family declaration occurrence.
    KernelStructuralTypeDeclaration,
    /// A trusted compiler-kernel intrinsic callable declaration occurrence.
    KernelFunctionDeclaration,
    /// An authenticated compiler-known Core type declaration occurrence.
    CoreTypeDeclaration,
    /// An authenticated bodyless Core callable operation occurrence.
    CoreOperationDeclaration,
    /// An authenticated target-owned carrier type declaration occurrence.
    TargetCarrierDeclaration,
    /// The authenticated target-owned `C.Ptr` constructor occurrence.
    TargetPointerConstructorDeclaration,
    /// An authenticated target-owned callable operation occurrence.
    CompilerOperationDeclaration,
    /// An authenticated non-first-class C byte-region capability type.
    ForeignByteRegionTypeDeclaration,
    /// An authenticated non-first-class C byte-region construction operation.
    ForeignByteRegionOperationDeclaration,
    /// An ordinary source declaration implemented by an external symbol.
    ForeignFunctionDeclaration,
    /// An alias declaration occurrence.
    AliasDeclaration,
    /// A function declaration occurrence.
    FunctionDeclaration,
    /// A nominal struct declaration occurrence.
    ///
    StructDeclaration,
    /// A nominal enum declaration occurrence.
    EnumDeclaration,
    /// A case occurrence inside a nominal enum body.
    ///
    /// Cases retain exact syntax provenance but never enter lexical lookup.
    EnumCaseDeclaration,
    /// A stored-field occurrence inside a nominal struct body.
    ///
    /// Stored fields enter the syntax inventory for exact provenance, but do
    /// not become lexical declaration bindings.
    ///
    StoredFieldDeclaration,
    /// An interface declaration occurrence.
    InterfaceDeclaration,
    /// An anonymous plain or conformance implementation occurrence.
    ImplementationDeclaration,
    /// One bodyless callable requirement inside an interface.
    FunctionRequirement,
    /// One parameter occurrence in a function requirement.
    ///
    FunctionRequirementParameter,
    /// One parameter occurrence in a generic declaration's telescope.
    GenericParameter,
    /// One runtime parameter occurrence in a function declaration.
    FunctionParameter,
}

/// Durable origin data for one syntax occurrence indexed during checking.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IndexedSyntax {
    origin: SourceSyntaxOrigin,
    kind: IndexedSyntaxKind,
}

impl IndexedSyntax {
    /// Returns the source coordinate information kept for diagnostics.
    pub fn origin(self) -> SourceSyntaxOrigin {
        self.origin
    }

    /// Returns the kind of syntax occurrence that was indexed.
    pub fn kind(self) -> IndexedSyntaxKind {
        self.kind
    }
}

/// Identifies which source domain supplied one declaration syntax tree.
///
/// Source and prelude declarations share the same indexing algorithms and
/// semantic content. The domain affects only durable provenance: every syntax
/// declaration descended from a prelude root remains a prelude declaration,
/// even when it is nested inside an interface or implementation body.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum DeclarationSyntaxDomain {
    /// Syntax supplied by a checked environment or primary-source module.
    Source,
    /// Syntax supplied by the embedded language prelude.
    Prelude,
}

/// The syntax domain and root scope used while indexing one declaration tree.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct SyntaxDeclarationSite {
    domain: DeclarationSyntaxDomain,
    code_block_index: usize,
    declaration_scope: ScopeID,
}

impl SyntaxDeclarationSite {
    fn new(
        domain: DeclarationSyntaxDomain,
        code_block_index: usize,
        declaration_scope: ScopeID,
    ) -> Self {
        Self {
            domain,
            code_block_index,
            declaration_scope,
        }
    }

    fn code_block_index(self) -> usize {
        self.code_block_index
    }

    fn origin(self, syntax: SyntaxID) -> DeclOrigin {
        match self.domain {
            DeclarationSyntaxDomain::Source => DeclOrigin::Source(syntax),
            DeclarationSyntaxDomain::Prelude => DeclOrigin::Prelude(syntax),
        }
    }

    fn declaration_scope(self) -> ScopeID {
        self.declaration_scope
    }
}

/// A declaration name, kept distinct from the declaration identity it labels.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclName {
    /// A declaration with a spelling that can participate in lexical lookup.
    Named(NamedDeclName),
    /// A declaration that retains identity without introducing a lookup key.
    Anonymous,
}

impl DeclName {
    fn named(text: impl Into<String>, written_span: Option<Span>) -> Self {
        Self::Named(NamedDeclName::new(text, written_span))
    }

    /// Returns the lookup spelling, or `None` for an anonymous declaration.
    pub fn text(&self) -> Option<&str> {
        match self {
            Self::Named(name) => Some(name.text()),
            Self::Anonymous => None,
        }
    }

    /// Returns the written name span when syntax supplied one.
    pub fn written_span(&self) -> Option<Span> {
        match self {
            Self::Named(name) => name.written_span(),
            Self::Anonymous => None,
        }
    }
}

/// The spelling and optional source location of one named declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NamedDeclName {
    text: String,
    written_span: Option<Span>,
}

impl NamedDeclName {
    fn new(text: impl Into<String>, written_span: Option<Span>) -> Self {
        Self {
            text: text.into(),
            written_span,
        }
    }

    /// Returns the spelling used for lexical lookup.
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Returns the span of the written spelling, when one exists.
    pub fn written_span(&self) -> Option<Span> {
        self.written_span
    }
}

/// The compiler operation responsible for one synthesized declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SynthesizedDeclRole {
    /// The implicit `This` parameter that turns an interface into a protocol.
    InterfaceThisParameter,
    /// The fresh hidden type parameter introduced for one `some` function parameter.
    ArgumentPositionSomeTypeParameter {
        /// The runtime parameter whose annotation introduced the binder.
        ///
        parameter_ordinal: usize,
    },
}

/// Provenance for a declaration synthesized beneath another declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SynthesizedDeclOrigin {
    parent: DeclBindingID,
    role: SynthesizedDeclRole,
    diagnostic_anchor: Option<Span>,
}

impl SynthesizedDeclOrigin {
    fn new(
        parent: DeclBindingID,
        role: SynthesizedDeclRole,
        diagnostic_anchor: Option<Span>,
    ) -> Self {
        Self {
            parent,
            role,
            diagnostic_anchor,
        }
    }

    /// Returns the same-program declaration that caused synthesis.
    pub fn parent(self) -> DeclBindingID {
        self.parent
    }

    /// Returns the explicit compiler role that caused synthesis.
    pub fn role(self) -> SynthesizedDeclRole {
        self.role
    }

    /// Returns the source location suitable for explaining the synthesis.
    pub fn diagnostic_anchor(self) -> Option<Span> {
        self.diagnostic_anchor
    }
}

/// Describes how a declaration entered the semantic program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeclOrigin {
    /// Ordinary environment or primary-source syntax introduced the declaration.
    Source(SyntaxID),
    /// The declaration was introduced by Lace prelude syntax.
    Prelude(SyntaxID),
    /// The declaration was synthesized by the compiler beneath another one.
    Synthesized(SynthesizedDeclOrigin),
    /// The declaration was bound from exact trusted compiler-kernel syntax.
    Kernel(SyntaxID),
    /// The declaration was authenticated from the exact Core environment component.
    Core(SyntaxID),
    /// The declaration was authenticated from a compiler-owned target component.
    TargetFacility(SyntaxID),
}

/// One logical declaration, with optional lexical lookup participation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclBinding {
    origin: DeclOrigin,
    module: ModuleID,
    name: DeclName,
    containing_scope: ScopeID,
    outermost_content: DeclContentID,
}

impl DeclBinding {
    /// Returns where this declaration came from.
    pub fn origin(&self) -> DeclOrigin {
        self.origin
    }

    /// Returns the logical module that owns this declaration.
    ///
    /// Syntax origin and module provenance are deliberately independent: one
    /// literate syntax occurrence can be expanded into distinct module-owned
    /// declarations, and synthesized children inherit their lexical owner.
    pub fn module(&self) -> ModuleID {
        self.module
    }

    /// Returns the declaration's explicit named or anonymous state.
    pub fn name(&self) -> &DeclName {
        &self.name
    }

    /// Returns the lexical scope that owns this binding.
    pub fn containing_scope(&self) -> ScopeID {
        self.containing_scope
    }

    /// Returns the content denoted by an unspecialized use of this binding.
    pub fn outermost_content(&self) -> DeclContentID {
        self.outermost_content
    }
}

/// One semantic layer belonging to a logical declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclContent {
    binding: DeclBindingID,
    outer_content: Option<DeclContentID>,
    kind: DeclContentKind,
}

impl DeclContent {
    /// Returns the one logical declaration that owns this layer.
    pub fn binding(&self) -> DeclBindingID {
        self.binding
    }

    /// Returns the generic or other content layer enclosing this layer.
    pub fn outer_content(&self) -> Option<DeclContentID> {
        self.outer_content
    }

    /// Returns the semantic kind of this content layer.
    pub fn kind(&self) -> &DeclContentKind {
        &self.kind
    }
}

/// Semantic-content forms represented by the first declaration index.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclContentKind {
    /// A transparent alias whose value is computed by a semantic query.
    Alias(AliasDeclContent),
    /// A function declaration's concrete callable content.
    Function(FunctionDeclContent),
    /// A bodyless ordinary-source function backed by checked foreign linkage.
    ForeignFunction(ForeignFunctionDeclContent),
    /// A nominal struct declaration's type-denoting content.
    ///
    Struct(StructDeclContent),
    /// A nominal enum declaration's type-denoting content.
    Enum(EnumDeclContent),
    /// One runtime parameter introduced by function content.
    FunctionParameter(FunctionParameterDeclContent),
    /// A generic binder layer wrapping another content layer.
    Generic(GenericDeclContent),
    /// One typed compile-time parameter introduced by generic content.
    GenericParameter(GenericParameterDeclContent),
    /// The fully applied semantic content introduced by an interface.
    Protocol(ProtocolDeclContent),
    /// One bodyless callable requirement owned by protocol content.
    FunctionRequirement(FunctionRequirementDeclContent),
    /// One runtime parameter introduced by a function requirement.
    ///
    FunctionRequirementParameter(FunctionRequirementParameterDeclContent),
    /// One anonymous plain or conformance implementation body.
    Implementation(ImplementationDeclContent),
    /// A type supplied by the compiler's semantic kernel.
    BuiltinType(BuiltinTypeDeclContent),
    /// A compiler-owned structural type family named by trusted kernel source.
    KernelStructuralType(KernelStructuralTypeDeclContent),
    /// A structural type family authenticated from compiler-distributed Core source.
    CoreStructuralType(CoreStructuralTypeDeclContent),
    /// An ordinary scalar type authenticated from compiler-distributed Core source.
    CoreScalarType(CoreScalarTypeDeclContent),
    /// The permanent String value type authenticated from Core source.
    CoreStringType(CoreStringTypeDeclContent),
    /// An irreducible callable supplied by the compiler's semantic kernel.
    KernelIntrinsic(KernelIntrinsicDeclContent),
    /// A target-owned carrier authenticated from an exact environment component.
    TargetCarrier(TargetCarrierDeclContent),
    /// The target-owned `C.Ptr` constructor authenticated from the C component.
    TargetPointerConstructor(TargetPointerConstructorDeclContent),
    /// A bodyless callable authenticated by one closed compiler-operation family.
    CompilerOperation(CompilerOperationDeclContent),
    /// A non-first-class byte-region capability authenticated from `C`.
    ForeignByteRegionType(ForeignByteRegionTypeDeclContent),
    /// A non-first-class Array or String byte-region operation authenticated from `C`.
    ForeignByteRegionOperation(ForeignByteRegionOperationDeclContent),
}

/// Declaration content for one checked foreign callable.
///
/// The content keeps only the facts required by ordinary declaration and call
/// seams. Target linkage, source metadata, and ABI views remain authoritative
/// in [`crate::ForeignFunctionStore`], selected by `foreign_function`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ForeignFunctionDeclContent {
    foreign_function: ForeignFunctionID,
    signature: crate::CallableSignature,
}

impl ForeignFunctionDeclContent {
    /// Returns the exact foreign-function store identity.
    pub fn foreign_function(&self) -> ForeignFunctionID {
        self.foreign_function
    }

    /// Returns the logical signature consumed by ordinary call checking.
    pub fn signature(&self) -> &crate::CallableSignature {
        &self.signature
    }
}

/// Concrete content for a transparent compile-time alias.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AliasDeclContent;

/// Type-denoting content for one nominal struct declaration.
///
/// `structure` selects the owner-qualified definition in the struct store.
/// The selected [`DeclRef`] supplies the application environment, so the
/// declaration layer must not cache one checked type that would collapse every
/// generic application to the same value. Type resolution joins this source
/// identity with the selected reference in the canonical type store.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StructDeclContent {
    structure: StructID,
}

impl StructDeclContent {
    /// Returns the nominal struct identity denoted by this declaration.
    pub fn struct_id(self) -> StructID {
        self.structure
    }
}

/// Type-denoting inner content for one nominal enum declaration.
///
/// The selected [`DeclRef`] supplies an applied generic environment when this
/// content is wrapped by [`GenericDeclContent`]. Cases are owner-qualified
/// members in [`crate::EnumStore`], not declaration content or lexical
/// bindings, and remain shared by every application.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EnumDeclContent {
    enumeration: EnumID,
}

impl EnumDeclContent {
    /// Returns the nominal enum identity denoted by this declaration.
    pub fn enum_id(self) -> EnumID {
        self.enumeration
    }
}

/// Type-denoting content for one authenticated target-owned carrier.
///
/// The carrier identity selects a target fact but does not copy its ABI layout.
/// `checked_type` is the canonical type term published by qualified lookup.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TargetCarrierDeclContent {
    carrier: TargetCarrier,
    checked_type: CheckedTypeTerm,
}

impl TargetCarrierDeclContent {
    /// Returns the authenticated target-carrier identity.
    pub fn carrier(self) -> TargetCarrier {
        self.carrier
    }

    /// Returns the canonical checked type introduced by this declaration.
    pub fn checked_type(self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// Declaration content for the authenticated target-owned pointer constructor.
///
/// This content is intentionally distinct from [`GenericDeclContent`]. Its
/// written binder is metadata on the target-facility registry, while the exact
/// authenticated constructor identity is the only authority used at an
/// application site.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TargetPointerConstructorDeclContent {
    constructor: TargetPointerConstructorID,
}

/// Callable content for one authenticated compiler operation.
///
/// The sealed identity prevents an ordinary source function from acquiring
/// compiler-provided lowering behavior. Its source-resolved canonical signature is the
/// same fact used by ordinary argument matching and HIR call construction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompilerOperationDeclContent {
    operation: CompilerOperationID,
    signature: crate::CallableSignature,
}

impl CompilerOperationDeclContent {
    /// Returns the sealed compiler-operation identity.
    pub fn operation(&self) -> CompilerOperationID {
        self.operation
    }

    /// Returns the authenticated canonical callable signature.
    pub fn signature(&self) -> &crate::CallableSignature {
        &self.signature
    }
}

/// Type-denoting content for one compiler-authenticated region capability.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ForeignByteRegionTypeDeclContent {
    region_type: ForeignByteRegionTypeID,
    checked_type: CheckedTypeTerm,
}

impl ForeignByteRegionTypeDeclContent {
    /// Returns the exact authenticated declaration identity.
    pub const fn region_type(self) -> ForeignByteRegionTypeID {
        self.region_type
    }

    /// Returns the canonical non-first-class capability type.
    pub const fn checked_type(self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// Content for a region constructor that is intentionally not a callable.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ForeignByteRegionOperationDeclContent {
    operation: ForeignByteRegionOperationID,
}

impl ForeignByteRegionOperationDeclContent {
    /// Returns the exact authenticated region operation.
    pub const fn operation(self) -> ForeignByteRegionOperationID {
        self.operation
    }
}

impl TargetPointerConstructorDeclContent {
    /// Returns the exact authenticated constructor identity.
    pub fn constructor(self) -> TargetPointerConstructorID {
        self.constructor
    }
}

/// Concrete function content and the runtime bindings visible in its body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionDeclContent {
    parameters: Vec<DeclBindingID>,
    body_scope: ScopeID,
}

impl FunctionDeclContent {
    /// Returns runtime parameter bindings in declaration order.
    pub fn parameters(&self) -> &[DeclBindingID] {
        &self.parameters
    }

    /// Returns the lexical scope used to check this function's body.
    ///
    /// Every runtime parameter is visible in this one scope. Its parent is the
    /// completed generic telescope for a generic function and the enclosing
    /// declaration scope for an ordinary function.
    pub fn body_scope(&self) -> ScopeID {
        self.body_scope
    }
}

/// Concrete content for one runtime parameter of a function declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FunctionParameterDeclContent {
    function_content: DeclContentID,
    ordinal: usize,
    opaque_type_parameter: Option<DeclBindingID>,
}

impl FunctionParameterDeclContent {
    /// Returns the concrete function content that owns this parameter.
    pub fn function_content(self) -> DeclContentID {
        self.function_content
    }

    /// Returns the parameter's zero-based position in its function signature.
    pub fn ordinal(self) -> usize {
        self.ordinal
    }

    /// Returns the hidden type binder introduced by this parameter's direct
    /// `some InterfaceExpression` annotation, when present.
    ///
    /// The binder belongs to the function's generic telescope rather than to
    /// the runtime parameter itself. Retaining the relationship here lets
    /// callable-signature checking recover the exact rigid type without
    /// rediscovering identities from syntax or positional conventions.
    pub fn opaque_type_parameter(self) -> Option<DeclBindingID> {
        self.opaque_type_parameter
    }
}

/// A generic layer shared by every declaration form that can be generic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericDeclContent {
    parameters: Vec<DeclBindingID>,
    parameter_scope: ScopeID,
    inner_content: DeclContentID,
}

impl GenericDeclContent {
    /// Returns typed compile-time parameter bindings in declaration order.
    pub fn parameters(&self) -> &[DeclBindingID] {
        &self.parameters
    }

    /// Returns the scope in which every parameter is visible.
    ///
    /// Each parameter annotation is checked in an earlier prefix scope stored
    /// on its [`GenericParameterDeclContent`]. The final scope is therefore the
    /// correct starting point for checking the wrapped declaration.
    pub fn parameter_scope(&self) -> ScopeID {
        self.parameter_scope
    }

    /// Returns the concrete content wrapped by this generic layer.
    pub fn inner_content(&self) -> DeclContentID {
        self.inner_content
    }
}

/// Concrete content for one binding in a generic declaration's telescope.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GenericParameterDeclContent {
    generic_content: DeclContentID,
    ordinal: usize,
    annotation_scope: ScopeID,
}

impl GenericParameterDeclContent {
    /// Returns the generic content that owns this parameter.
    pub fn generic_content(self) -> DeclContentID {
        self.generic_content
    }

    /// Returns the parameter's zero-based position in its telescope.
    pub fn ordinal(self) -> usize {
        self.ordinal
    }

    /// Returns the prefix scope used to check this parameter's annotation.
    ///
    /// The scope contains all earlier binders and excludes this binder and all
    /// later binders.
    pub fn annotation_scope(self) -> ScopeID {
        self.annotation_scope
    }
}

/// Concrete protocol content wrapped by an interface's complete telescope.
///
/// A source interface always has an outer [`GenericDeclContent`], even when it
/// writes no generic parameters, because the internal telescope begins with
/// synthesized `This`. This inner record makes the semantic role explicit: the
/// first parameter is the conforming subject, and the ordered requirement list
/// is the protocol contract used to construct witnesses.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolDeclContent {
    this_parameter: DeclBindingID,
    requirement_scope: ScopeID,
    requirements: Vec<DeclBindingID>,
}

impl ProtocolDeclContent {
    /// Returns the synthesized subject parameter at telescope ordinal zero.
    pub fn this_parameter(&self) -> DeclBindingID {
        self.this_parameter
    }

    /// Returns the unordered lexical scope containing requirement names.
    ///
    /// The scope's parent is the completed interface telescope. Its name
    /// buckets support deterministic lookup but confer no priority between
    /// requirements with the same spelling.
    pub fn requirement_scope(&self) -> ScopeID {
        self.requirement_scope
    }

    /// Returns requirement bindings in source declaration order.
    pub fn requirements(&self) -> &[DeclBindingID] {
        &self.requirements
    }
}

/// Bodyless callable content belonging to one protocol requirement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionRequirementDeclContent {
    protocol_content: DeclContentID,
    ordinal: usize,
    parameters: Vec<DeclBindingID>,
    parameter_scope: ScopeID,
}

impl FunctionRequirementDeclContent {
    /// Returns the protocol that owns this requirement.
    pub fn protocol_content(&self) -> DeclContentID {
        self.protocol_content
    }

    /// Returns this requirement's zero-based source position.
    pub fn ordinal(&self) -> usize {
        self.ordinal
    }

    /// Returns requirement parameter bindings in signature order.
    ///
    pub fn parameters(&self) -> &[DeclBindingID] {
        &self.parameters
    }

    /// Returns the scope containing all requirement parameter bindings.
    ///
    /// This scope has the requirement's completed generic telescope as its
    /// parent. It is retained for future checked requirement facts even though
    /// a bodyless requirement has no executable body.
    ///
    pub fn parameter_scope(&self) -> ScopeID {
        self.parameter_scope
    }
}

/// One runtime parameter declared by a bodyless function requirement.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FunctionRequirementParameterDeclContent {
    requirement_content: DeclContentID,
    ordinal: usize,
}

impl FunctionRequirementParameterDeclContent {
    /// Returns the concrete requirement content that owns this parameter.
    pub fn requirement_content(self) -> DeclContentID {
        self.requirement_content
    }

    /// Returns this parameter's zero-based position in the requirement.
    pub fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// The source form represented by anonymous implementation content.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ImplementationKind {
    /// An organizational implementation that contributes target members only.
    Plain,
    /// An unnamed conformance candidate eligible for automatic resolution.
    Conformance,
}

/// Concrete content for one anonymous implementation declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImplementationDeclContent {
    kind: ImplementationKind,
    telescope_scope: ScopeID,
    member_scope: ScopeID,
    direct_members: Vec<DeclBindingID>,
}

impl ImplementationDeclContent {
    /// Returns whether the source wrote a plain or conformance implementation.
    pub fn kind(&self) -> ImplementationKind {
        self.kind
    }

    /// Returns the scope containing the implementation's complete telescope.
    pub fn telescope_scope(&self) -> ScopeID {
        self.telescope_scope
    }

    /// Returns the implementation-owned scope containing direct members.
    ///
    /// Requirement matching must inspect [`Self::direct_members`] rather than
    /// walking outward from this scope. The enclosing lexical scopes form a
    /// distinct fallback tier in the later semantic matching operation.
    pub fn member_scope(&self) -> ScopeID {
        self.member_scope
    }

    /// Returns direct member bindings in source declaration order.
    ///
    /// Source order is retained for diagnostics and deterministic dumps only;
    /// it is never a requirement-selection priority.
    pub fn direct_members(&self) -> &[DeclBindingID] {
        &self.direct_members
    }
}

/// A source binding illegally attempting to shadow an interface's synthesized `This`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReservedInterfaceThisBinding {
    span: Span,
}

impl ReservedInterfaceThisBinding {
    /// Returns the written binding span that violates the reservation.
    pub fn span(self) -> Span {
        self.span
    }
}

impl fmt::Display for ReservedInterfaceThisBinding {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("interface declarations cannot shadow synthesized `This`")
    }
}

impl Error for ReservedInterfaceThisBinding {}

/// A direct implementation member that cannot enter its owner's inventory.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ImplementationMemberError {
    /// The selected declaration content is absent or is not an implementation.
    UnknownImplementation {
        implementation_content: DeclContentID,
    },
    /// The prospective binding is absent from this declaration inventory.
    UnknownMember { member: DeclBindingID },
    /// Anonymous declarations have identity but are not direct named members.
    AnonymousMember { member: DeclBindingID },
    /// The binding belongs to a different lexical implementation body.
    MemberOutsideImplementationScope {
        member: DeclBindingID,
        expected_scope: ScopeID,
        actual_scope: ScopeID,
    },
    /// The same direct member was recorded more than once.
    DuplicateMember { member: DeclBindingID },
}

impl fmt::Display for ImplementationMemberError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownImplementation { .. } => {
                formatter.write_str("direct member owner is not indexed implementation content")
            }
            Self::UnknownMember { .. } => {
                formatter.write_str("direct implementation member is not indexed")
            }
            Self::AnonymousMember { .. } => formatter
                .write_str("an anonymous declaration cannot be a direct implementation member"),
            Self::MemberOutsideImplementationScope { .. } => formatter
                .write_str("direct member belongs to a different implementation member scope"),
            Self::DuplicateMember { .. } => {
                formatter.write_str("direct implementation member was recorded more than once")
            }
        }
    }
}

impl Error for ImplementationMemberError {}

/// Stable identities allocated for one indexed source function.
///
/// A non-generic function exposes its function content directly. A generic
/// function instead exposes an outer generic layer, while `function_content`
/// deliberately identifies the wrapped callable definition. Keeping both
/// identities explicit prevents semantic queries from rediscovering the
/// content relationship through syntax or names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct IndexedFunctionDeclaration {
    binding: DeclBindingID,
    exposed_content: DeclContentID,
    function_content: DeclContentID,
    generic_content: Option<DeclContentID>,
    signature_scope: ScopeID,
}

impl IndexedFunctionDeclaration {
    pub(crate) fn binding(self) -> DeclBindingID {
        self.binding
    }

    pub(crate) fn exposed_content(self) -> DeclContentID {
        self.exposed_content
    }

    pub(crate) fn function_content(self) -> DeclContentID {
        self.function_content
    }

    pub(crate) fn generic_content(self) -> Option<DeclContentID> {
        self.generic_content
    }

    pub(crate) fn signature_scope(self) -> ScopeID {
        self.signature_scope
    }
}

/// Stable declaration-graph identities allocated for one nominal struct.
///
/// A struct contributes one named lexical binding and one inner type-denoting
/// content layer. A generic struct interposes the ordinary `Generic` content
/// wrapper between that binding and its inner `Struct` content; a non-generic
/// binding selects the `Struct` layer directly. Fields deliberately do not
/// appear here: the struct store owns their ordered, owner-qualified
/// identities, while the declaration index records each field only as a
/// source syntax occurrence.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct IndexedStructDeclaration {
    syntax: SyntaxID,
    binding: DeclBindingID,
    content: DeclContentID,
    generic_content: Option<DeclContentID>,
    signature_scope: ScopeID,
}

impl IndexedStructDeclaration {
    /// Returns the indexed source occurrence for the struct declaration.
    ///
    pub(crate) fn syntax(self) -> SyntaxID {
        self.syntax
    }

    /// Returns the lexical binding introduced by the nominal type name.
    ///
    pub(crate) fn binding(self) -> DeclBindingID {
        self.binding
    }

    /// Returns the type-denoting content selected by the struct binding.
    ///
    pub(crate) fn content(self) -> DeclContentID {
        self.content
    }

    /// Returns the generic wrapper around the struct content, when present.
    pub(crate) fn generic_content(self) -> Option<DeclContentID> {
        self.generic_content
    }

    /// Returns the scope containing the complete written telescope.
    pub(crate) fn signature_scope(self) -> ScopeID {
        self.signature_scope
    }
}

/// Stable declaration-graph identities allocated for one nominal enum.
///
/// A generic enum has the same `Generic -> Enum` declaration shape as a generic
/// struct. The outer layer owns the telescope while the inner layer owns the
/// one source nominal identity and case inventory. Cases remain solely in the
/// enum store and are never declarations in either layer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct IndexedEnumDeclaration {
    syntax: SyntaxID,
    binding: DeclBindingID,
    content: DeclContentID,
    generic_content: Option<DeclContentID>,
    signature_scope: ScopeID,
}

impl IndexedEnumDeclaration {
    pub(crate) fn syntax(self) -> SyntaxID {
        self.syntax
    }

    pub(crate) fn binding(self) -> DeclBindingID {
        self.binding
    }

    pub(crate) fn content(self) -> DeclContentID {
        self.content
    }

    pub(crate) fn generic_content(self) -> Option<DeclContentID> {
        self.generic_content
    }

    pub(crate) fn signature_scope(self) -> ScopeID {
        self.signature_scope
    }
}

/// Stable identities allocated for one bodyless function requirement.
///
/// Requirements deliberately do not reuse [`FunctionDeclContent`]. Although
/// both forms share callable signature syntax, only an ordinary function owns
/// an executable body. The exposed content can nevertheless be generic, in
/// which case `requirement_content` identifies the concrete callable contract
/// wrapped by that generic layer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct IndexedFunctionRequirementDeclaration {
    binding: DeclBindingID,
    exposed_content: DeclContentID,
    requirement_content: DeclContentID,
    generic_content: Option<DeclContentID>,
    signature_scope: ScopeID,
}

#[allow(
    dead_code,
    reason = "the complete indexing result retains accessors used by focused graph-invariant tests"
)]
impl IndexedFunctionRequirementDeclaration {
    pub(crate) fn binding(self) -> DeclBindingID {
        self.binding
    }

    pub(crate) fn exposed_content(self) -> DeclContentID {
        self.exposed_content
    }

    pub(crate) fn requirement_content(self) -> DeclContentID {
        self.requirement_content
    }

    pub(crate) fn generic_content(self) -> Option<DeclContentID> {
        self.generic_content
    }

    pub(crate) fn signature_scope(self) -> ScopeID {
        self.signature_scope
    }
}

/// Complete declaration-graph identities allocated for one source interface.
///
/// The `generic_content` is always the content exposed by the named binding.
/// Its first parameter is `this_parameter`; any written parameters follow in
/// source order. `requirement_contents` similarly preserves source order and
/// contains each requirement's exposed content, which is the exact identity
/// consumed by the nominal protocol constructor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct IndexedInterfaceDeclaration {
    binding: DeclBindingID,
    generic_content: DeclContentID,
    protocol_content: DeclContentID,
    this_parameter: DeclBindingID,
    written_parameters: Vec<DeclBindingID>,
    requirement_bindings: Vec<DeclBindingID>,
    requirement_contents: Vec<DeclContentID>,
    telescope_scope: ScopeID,
    requirement_scope: ScopeID,
}

#[allow(
    dead_code,
    reason = "the complete indexing result retains accessors used by focused graph-invariant tests"
)]
impl IndexedInterfaceDeclaration {
    pub(crate) fn binding(&self) -> DeclBindingID {
        self.binding
    }

    pub(crate) fn generic_content(&self) -> DeclContentID {
        self.generic_content
    }

    pub(crate) fn protocol_content(&self) -> DeclContentID {
        self.protocol_content
    }

    pub(crate) fn this_parameter(&self) -> DeclBindingID {
        self.this_parameter
    }

    pub(crate) fn written_parameters(&self) -> &[DeclBindingID] {
        &self.written_parameters
    }

    pub(crate) fn requirement_bindings(&self) -> &[DeclBindingID] {
        &self.requirement_bindings
    }

    pub(crate) fn requirement_contents(&self) -> &[DeclContentID] {
        &self.requirement_contents
    }

    pub(crate) fn telescope_scope(&self) -> ScopeID {
        self.telescope_scope
    }

    pub(crate) fn requirement_scope(&self) -> ScopeID {
        self.requirement_scope
    }
}

/// Stable shell identities allocated for one anonymous implementation.
///
/// Body declarations are indexed later into `member_scope`, after every
/// top-level declaration shell exists. This separation lets the program build
/// a complete identity graph before any semantic query attempts name lookup.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct IndexedImplementationDeclaration {
    binding: DeclBindingID,
    exposed_content: DeclContentID,
    implementation_content: DeclContentID,
    generic_content: Option<DeclContentID>,
    telescope_scope: ScopeID,
    member_scope: ScopeID,
}

impl IndexedImplementationDeclaration {
    #[allow(
        dead_code,
        reason = "the binding accessor is a focused declaration-index contract seam"
    )]
    pub(crate) fn binding(self) -> DeclBindingID {
        self.binding
    }

    pub(crate) fn exposed_content(self) -> DeclContentID {
        self.exposed_content
    }

    pub(crate) fn implementation_content(self) -> DeclContentID {
        self.implementation_content
    }

    pub(crate) fn generic_content(self) -> Option<DeclContentID> {
        self.generic_content
    }

    pub(crate) fn telescope_scope(self) -> ScopeID {
        self.telescope_scope
    }

    pub(crate) fn member_scope(self) -> ScopeID {
        self.member_scope
    }
}

/// Compiler-known type content introduced through the ordinary declaration graph.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BuiltinTypeDeclContent {
    role: KernelPrimitiveTypeRole,
    checked_type: CheckedTypeTerm,
}

impl BuiltinTypeDeclContent {
    /// Returns the validated compiler role that authorizes this binding.
    pub fn role(self) -> KernelPrimitiveTypeRole {
        self.role
    }

    /// Returns the checked type term represented by this declaration.
    pub fn checked_type(self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// Structural type-family content authenticated through the kernel graph.
///
/// The role records the compiler contract while the surrounding binding and
/// checked-kernel registry retain exact source and declaration identity. This
/// content intentionally carries no closed [`CheckedTypeTerm`]: `Tuple` names
/// a variable-arity family whose applications are canonicalized separately.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct KernelStructuralTypeDeclContent {
    role: KernelStructuralTypeRole,
}

/// Declaration content for one authenticated Core structural type family.
///
/// The closed role lets later type application distinguish this content from
/// nominal structs and from unauthenticated declarations with the same
/// spelling. The checked Core registry separately retains the exact completed
/// declaration reference because content cannot contain its own identity
/// before append-only binding allocates it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CoreStructuralTypeDeclContent {
    structural_type: CoreStructuralType,
}

/// Type-denoting content for one authenticated ordinary Core scalar.
///
/// Unlike a structural family, this content publishes a closed checked type
/// term. Unlike a target carrier, it supplies no ABI or foreign-object
/// representation evidence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CoreScalarTypeDeclContent {
    scalar_type: CoreScalarType,
    checked_type: CheckedTypeTerm,
}

/// Type-denoting content for the permanent authenticated `Core.String` identity.
///
/// This content carries no storage or ABI promise. Literal payload and
/// observation semantics live in checked HIR rather than in a source spelling
/// or physical representation attached to the type declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CoreStringTypeDeclContent {
    checked_type: CheckedTypeTerm,
}

impl CoreStringTypeDeclContent {
    /// Returns the canonical checked String type introduced by this declaration.
    pub const fn checked_type(self) -> CheckedTypeTerm {
        self.checked_type
    }
}

impl CoreScalarTypeDeclContent {
    /// Returns the authenticated scalar role.
    pub fn scalar_type(self) -> CoreScalarType {
        self.scalar_type
    }

    /// Returns the canonical checked type introduced by this declaration.
    pub fn checked_type(self) -> CheckedTypeTerm {
        self.checked_type
    }
}

impl CoreStructuralTypeDeclContent {
    /// Returns the closed structural family role.
    pub fn structural_type(self) -> CoreStructuralType {
        self.structural_type
    }
}

impl KernelStructuralTypeDeclContent {
    /// Returns the kernel role authorizing this structural family declaration.
    pub fn role(self) -> KernelStructuralTypeRole {
        self.role
    }
}

/// Compiler-known callable content introduced through the declaration graph.
///
/// The exact intrinsic identity owns the hidden declaration spelling and
/// static signature contract. This content separately retains the checked
/// signature derived from trusted source, but only after bootstrap has proven
/// that evidence equal to the identity-owned contract. Later semantic queries
/// can therefore inspect source meaning without treating it as authority.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KernelIntrinsicDeclContent {
    intrinsic: KernelIntrinsic,
    checked_signature: CheckedKernelIntrinsicSignature,
}

impl KernelIntrinsicDeclContent {
    /// Returns the irreducible compiler-kernel callable identity.
    pub fn intrinsic(&self) -> KernelIntrinsic {
        self.intrinsic
    }

    /// Returns checked evidence retained from the written kernel signature.
    ///
    /// Bootstrap compared this source-derived value with the independent
    /// identity-owned contract before publishing the declaration.
    pub fn checked_signature(&self) -> &CheckedKernelIntrinsicSignature {
        &self.checked_signature
    }
}

/// A declaration-content selection under an interned specialization context.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DeclRef {
    content: DeclContentID,
    substitutions: SubstitutionEnvironmentID,
}

/// Declaration-graph proof for one nominal struct application.
///
/// A struct type is not identified by an arbitrary pair of same-program IDs.
/// The selected content must be the exact inner `Struct` layer for `structure`,
/// and its environment must either be the unique empty environment for a
/// non-generic declaration or the frame that applies its enclosing generic
/// layer. Only [`DeclarationIndex::select_struct_type`] can construct this
/// proof, so type interning cannot accidentally pair a source identity with a
/// function, another struct, or an unrelated specialization frame.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct StructTypeSelection {
    structure: StructID,
    declaration: DeclRef,
    application: Option<StructTypeApplicationSelection>,
}

/// Declaration-graph proof for one nominal enum template or application.
///
/// The selected inner content always owns the requested source enum. A direct
/// declaration carries the canonical empty environment, while a generic inner
/// layer carries the exact application of its own enclosing generic.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct EnumTypeSelection {
    enumeration: EnumID,
    declaration: DeclRef,
    application: Option<EnumTypeApplicationSelection>,
}

impl EnumTypeSelection {
    pub(crate) fn enum_id(&self) -> EnumID {
        self.enumeration
    }

    pub(crate) fn declaration(&self) -> DeclRef {
        self.declaration
    }

    pub(crate) fn application(&self) -> Option<&EnumTypeApplicationSelection> {
        self.application.as_ref()
    }
}

/// Canonical application data proven by the declaration environment.
///
/// Keeping the generic reference and arguments inside the sealed struct
/// selection prevents type interning from accepting a separately manufactured
/// specialization term that disagrees with the selected declaration frame.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct StructTypeApplicationSelection {
    generic: DeclRef,
    arguments: Box<[CompileTimeNormalForm]>,
}

/// Canonical application data proven for one selected generic enum.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct EnumTypeApplicationSelection {
    generic: DeclRef,
    arguments: Box<[CompileTimeNormalForm]>,
}

impl EnumTypeApplicationSelection {
    pub(crate) fn generic(&self) -> DeclRef {
        self.generic
    }

    pub(crate) fn arguments(&self) -> &[CompileTimeNormalForm] {
        &self.arguments
    }
}

impl StructTypeSelection {
    /// Returns the source definition shared by every application.
    pub(crate) fn structure(&self) -> StructID {
        self.structure
    }

    /// Returns the exact selected inner content and application environment.
    pub(crate) fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the exact generic frame for an applied source declaration.
    pub(crate) fn application(&self) -> Option<&StructTypeApplicationSelection> {
        self.application.as_ref()
    }

    /// Creates isolated representation evidence for type-store white-box tests.
    #[cfg(test)]
    pub(crate) fn for_test(structure: StructID, declaration: DeclRef) -> Self {
        Self {
            structure,
            declaration,
            application: None,
        }
    }
}

impl StructTypeApplicationSelection {
    /// Returns the exact generic declaration selected above the struct layer.
    pub(crate) fn generic(&self) -> DeclRef {
        self.generic
    }

    /// Returns canonical arguments in the declaration telescope's order.
    pub(crate) fn arguments(&self) -> &[CompileTimeNormalForm] {
        &self.arguments
    }
}

impl DeclRef {
    pub(crate) fn new(content: DeclContentID, substitutions: SubstitutionEnvironmentID) -> Self {
        Self {
            content,
            substitutions,
        }
    }

    /// Returns whether both constituent identities share one semantic owner.
    pub(crate) fn belongs_to_program(self, program: SemanticProgramID) -> bool {
        self.content.belongs_to(program) && self.substitutions.belongs_to(program)
    }

    /// Returns the selected declaration-content layer.
    pub fn content(self) -> DeclContentID {
        self.content
    }

    /// Returns the environment supplying enclosing generic arguments.
    pub fn substitutions(self) -> SubstitutionEnvironmentID {
        self.substitutions
    }
}

/// One indexed primitive declaration authenticated for a role and program.
///
/// Only [`DeclarationIndex::bind_kernel_primitive_type`] can construct this
/// proof. Registry publication therefore receives the role and owner checked
/// while the declaration's exact content was created, rather than independently
/// supplied values or authority recovered from spelling and array position.
#[derive(Clone, Copy)]
pub(crate) struct BoundKernelPrimitiveDeclaration {
    program: SemanticProgramID,
    role: KernelPrimitiveTypeRole,
    declaration: DeclRef,
}

impl BoundKernelPrimitiveDeclaration {
    /// Seals the role and exact declaration produced by primitive binding.
    fn new(
        program: SemanticProgramID,
        role: KernelPrimitiveTypeRole,
        declaration: DeclRef,
    ) -> Self {
        assert!(
            declaration.belongs_to_program(program),
            "a bound kernel primitive requires a same-program declaration"
        );
        Self {
            program,
            role,
            declaration,
        }
    }

    /// Returns the semantic revision that owns the bound declaration.
    pub(crate) fn program(self) -> SemanticProgramID {
        self.program
    }

    /// Returns the primitive role authenticated before declaration binding.
    pub(crate) fn role(self) -> KernelPrimitiveTypeRole {
        self.role
    }

    /// Returns the exact declaration reference created for this role.
    pub(crate) fn declaration(self) -> DeclRef {
        self.declaration
    }
}

/// One indexed structural-family declaration authenticated for a role.
///
/// Only [`DeclarationIndex::bind_kernel_structural_type`] constructs this
/// evidence, coupling registry publication to the exact content allocated
/// while consuming a validated trusted-source claim.
#[derive(Clone, Copy)]
pub(crate) struct BoundKernelStructuralTypeDeclaration {
    program: SemanticProgramID,
    role: KernelStructuralTypeRole,
    declaration: DeclRef,
}

impl BoundKernelStructuralTypeDeclaration {
    fn new(
        program: SemanticProgramID,
        role: KernelStructuralTypeRole,
        declaration: DeclRef,
    ) -> Self {
        assert!(
            declaration.belongs_to_program(program),
            "a bound kernel structural type requires a same-program declaration"
        );
        Self {
            program,
            role,
            declaration,
        }
    }

    pub(crate) fn program(self) -> SemanticProgramID {
        self.program
    }

    pub(crate) fn role(self) -> KernelStructuralTypeRole {
        self.role
    }

    pub(crate) fn declaration(self) -> DeclRef {
        self.declaration
    }
}

/// One indexed intrinsic declaration authenticated for an identity and program.
///
/// Only [`DeclarationIndex::bind_kernel_intrinsic`] can construct this
/// post-binding counterpart to [`CheckedKernelIntrinsicClaim`]. Its closed
/// construction path ties the resulting reference to the identity and checked
/// evidence consumed while creating its declaration content.
#[derive(Clone, Copy)]
pub(crate) struct BoundKernelIntrinsicDeclaration {
    program: SemanticProgramID,
    intrinsic: KernelIntrinsic,
    declaration: DeclRef,
}

impl BoundKernelIntrinsicDeclaration {
    /// Seals the identity and exact declaration produced by intrinsic binding.
    fn new(program: SemanticProgramID, intrinsic: KernelIntrinsic, declaration: DeclRef) -> Self {
        assert!(
            declaration.belongs_to_program(program),
            "a bound kernel intrinsic requires a same-program declaration"
        );
        Self {
            program,
            intrinsic,
            declaration,
        }
    }

    /// Returns the semantic revision that owns the bound declaration.
    pub(crate) fn program(self) -> SemanticProgramID {
        self.program
    }

    /// Returns the intrinsic identity authenticated before declaration binding.
    pub(crate) fn intrinsic(self) -> KernelIntrinsic {
        self.intrinsic
    }

    /// Returns the exact declaration reference created for this identity.
    pub(crate) fn declaration(self) -> DeclRef {
        self.declaration
    }
}

/// One canonical generic-substitution context owned by a checked program.
///
/// A frame records one application of an exact generic declaration reference.
/// Its parent is both the environment in which that generic was selected and
/// the context used to interpret every normalized argument. Consequently the
/// pair `(generic content, parent environment)` identifies the binder being
/// applied; neither its source name nor its unqualified content identity is a
/// sufficient substitute.
///
/// Environments form persistent chains. Specializing nested declarations
/// appends frames without copying or erasing substitutions for outer binders.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum SubstitutionEnvironment {
    /// The unique context containing no generic applications.
    Empty,
    /// One generic application appended to an enclosing context.
    Frame {
        /// The enclosing specialization context.
        parent: SubstitutionEnvironmentID,
        /// The exact generic content reference being applied.
        generic: DeclRef,
        /// Canonical arguments in generic-parameter declaration order.
        arguments: Box<[CompileTimeNormalForm]>,
        /// Implicit proofs in generic-requirement declaration order.
        evidence: Box<[ConformanceEvidence]>,
    },
}

impl SubstitutionEnvironment {
    /// Returns whether this environment supplies no specialization layers.
    pub fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    /// Returns the less-specialized enclosing environment, when present.
    pub fn parent(&self) -> Option<SubstitutionEnvironmentID> {
        match self {
            Self::Empty => None,
            Self::Frame { parent, .. } => Some(*parent),
        }
    }

    /// Returns the exact generic declaration reference applied by this frame.
    ///
    /// The reference includes the frame's parent environment. It therefore
    /// distinguishes two applications of the same content nested beneath
    /// distinct outer specializations.
    pub fn generic(&self) -> Option<DeclRef> {
        match self {
            Self::Empty => None,
            Self::Frame { generic, .. } => Some(*generic),
        }
    }

    /// Returns canonical arguments in generic-parameter declaration order.
    ///
    /// The empty environment has no arguments. For a frame, the slice length
    /// is exactly the arity of [`Self::generic`].
    pub fn arguments(&self) -> &[CompileTimeNormalForm] {
        match self {
            Self::Empty => &[],
            Self::Frame { arguments, .. } => arguments,
        }
    }

    /// Returns implicit conformance proofs in generic-requirement order.
    pub fn evidence(&self) -> &[ConformanceEvidence] {
        match self {
            Self::Empty => &[],
            Self::Frame { evidence, .. } => evidence,
        }
    }

    /// Returns the number of generic arguments introduced by this frame.
    pub fn argument_count(&self) -> usize {
        self.arguments().len()
    }
}

/// Why declaration content could not be paired with a specialization context.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeclarationSelectionError {
    /// The content ID is foreign to this declaration index or out of bounds.
    UnknownContent { content: DeclContentID },
    /// The environment ID is foreign to this declaration index or out of bounds.
    UnknownSubstitutionEnvironment {
        environment: SubstitutionEnvironmentID,
    },
    /// The selected content does not denote the requested source struct.
    ExpectedStructContent {
        structure: StructID,
        declaration: DeclRef,
    },
    /// The selected content does not denote the requested source enum.
    ExpectedEnumContent {
        enumeration: EnumID,
        declaration: DeclRef,
    },
    /// A non-generic enum was selected under a nonempty environment.
    UnexpectedEnumSpecialization { declaration: DeclRef },
    /// A non-generic struct was selected under a nonempty environment.
    UnexpectedStructSpecialization { declaration: DeclRef },
    /// A generic struct was not selected under its exact application frame.
    MissingStructSpecialization { declaration: DeclRef },
    /// A generic enum was not selected under its exact application frame.
    MissingEnumSpecialization { declaration: DeclRef },
}

impl fmt::Display for DeclarationSelectionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownContent { content } => write!(
                formatter,
                "declaration content {content:?} does not belong to this program"
            ),
            Self::UnknownSubstitutionEnvironment { environment } => write!(
                formatter,
                "substitution environment {environment:?} does not belong to this program"
            ),
            Self::ExpectedStructContent {
                structure,
                declaration,
            } => write!(
                formatter,
                "declaration reference {declaration:?} does not select source struct {structure:?}"
            ),
            Self::ExpectedEnumContent {
                enumeration,
                declaration,
            } => write!(
                formatter,
                "declaration reference {declaration:?} does not select source enum {enumeration:?}"
            ),
            Self::UnexpectedEnumSpecialization { declaration } => write!(
                formatter,
                "non-generic enum declaration {declaration:?} must use the empty environment"
            ),
            Self::UnexpectedStructSpecialization { declaration } => write!(
                formatter,
                "non-generic struct declaration {declaration:?} must use the empty environment"
            ),
            Self::MissingStructSpecialization { declaration } => write!(
                formatter,
                "generic struct declaration {declaration:?} must use its enclosing generic application frame"
            ),
            Self::MissingEnumSpecialization { declaration } => write!(
                formatter,
                "generic enum declaration {declaration:?} must use its enclosing generic application frame"
            ),
        }
    }
}

impl Error for DeclarationSelectionError {}

/// A violated precondition of specialization-environment construction or use.
///
/// The public specialization layer retains this representation-level failure
/// as a structured source beneath its semantic error and diagnostic vocabulary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SubstitutionEnvironmentError {
    /// A declaration reference does not resolve in this declaration index.
    UnknownGenericReference { generic: DeclRef },
    /// The referenced content is valid but is not a generic binder.
    ExpectedGenericContent { generic: DeclRef },
    /// The argument list does not match the binder's declared arity.
    WrongArgumentCount {
        generic: DeclRef,
        expected: usize,
        actual: usize,
    },
    /// The active environment does not resolve in this declaration index.
    UnknownEnvironment {
        environment: SubstitutionEnvironmentID,
    },
    /// A prospective parameter reference does not resolve in this index.
    UnknownParameterReference { parameter: DeclRef },
    /// The referenced content is valid but is not a generic parameter.
    ExpectedGenericParameterContent { parameter: DeclRef },
    /// An evidence identity belongs to another checked semantic program.
    ForeignConformanceEvidence { evidence_index: usize },
    /// An abstract requirement names a declaration absent from this inventory.
    UnknownAbstractRequirementGeneric {
        requirement: crate::GenericConformanceRequirementRef,
    },
    /// An abstract requirement's owner does not select generic content.
    ExpectedAbstractRequirementGeneric {
        requirement: crate::GenericConformanceRequirementRef,
    },
}

impl fmt::Display for SubstitutionEnvironmentError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownGenericReference { generic } => write!(
                formatter,
                "generic declaration reference {generic:?} does not belong to this program"
            ),
            Self::ExpectedGenericContent { generic } => write!(
                formatter,
                "declaration reference {generic:?} does not select generic content"
            ),
            Self::WrongArgumentCount {
                generic,
                expected,
                actual,
            } => write!(
                formatter,
                "generic declaration reference {generic:?} expects {expected} arguments but received {actual}"
            ),
            Self::UnknownEnvironment { environment } => write!(
                formatter,
                "substitution environment {environment:?} does not belong to this program"
            ),
            Self::UnknownParameterReference { parameter } => write!(
                formatter,
                "generic-parameter reference {parameter:?} does not belong to this program"
            ),
            Self::ExpectedGenericParameterContent { parameter } => write!(
                formatter,
                "declaration reference {parameter:?} does not select generic-parameter content"
            ),
            Self::ForeignConformanceEvidence { evidence_index } => write!(
                formatter,
                "conformance evidence {evidence_index} belongs to another checked program"
            ),
            Self::UnknownAbstractRequirementGeneric { requirement } => write!(
                formatter,
                "abstract requirement owner {:?} does not belong to this program",
                requirement.generic()
            ),
            Self::ExpectedAbstractRequirementGeneric { requirement } => write!(
                formatter,
                "abstract requirement owner {:?} does not select generic content",
                requirement.generic()
            ),
        }
    }
}

impl Error for SubstitutionEnvironmentError {}

/// One declaration found by a structured lookup operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LookupCandidate {
    declaration: DeclRef,
    contributing_scope: ScopeID,
}

impl LookupCandidate {
    /// Returns the declaration found by lookup.
    pub fn declaration(self) -> DeclRef {
        self.declaration
    }

    /// Returns the scope that contributed this candidate.
    pub fn contributing_scope(self) -> ScopeID {
        self.contributing_scope
    }
}

/// A raw same-name bucket retained until semantic namespace validation.
///
/// Only a bucket made entirely of functions with distinct canonical callable
/// signatures becomes a language-level overload set. Keeping the index
/// lossless lets validation diagnose every other same-name group at its
/// declarations instead of making indexing depend on semantic facts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OverloadSet {
    candidates: Vec<LookupCandidate>,
}

impl OverloadSet {
    /// Returns every declaration candidate in deterministic indexing order.
    ///
    /// This order exists for reproducible diagnostics.  It confers no semantic
    /// preference between candidates.
    pub fn candidates(&self) -> &[LookupCandidate] {
        &self.candidates
    }
}

/// The result of lexical lookup for one name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NameLookup {
    /// No visible declaration has the requested name.
    NotFound,
    /// Exactly one declaration has the requested name.
    Unique(LookupCandidate),
    /// Several declarations share the requested name.
    Overloaded(OverloadSet),
}

/// One lexical scope and its same-name declaration buckets.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Scope {
    owning_module: ModuleID,
    parent: Option<ScopeID>,
    kernel_intrinsics_visible: bool,
    names: HashMap<String, Vec<DeclBindingID>>,
}

impl Scope {
    /// Returns the lexically enclosing scope, if any.
    pub fn parent(&self) -> Option<ScopeID> {
        self.parent
    }

    /// Returns the logical module that owns declarations introduced here.
    ///
    /// Descendant telescope and body scopes retain the owner of their module
    /// root. The owner therefore remains exact without recovering provenance
    /// from a declaration's source span.
    pub fn owning_module(&self) -> ModuleID {
        self.owning_module
    }

    /// Reports whether compiler-kernel intrinsics participate in lookup here.
    ///
    /// This explicit visibility bit is inherited by lexical descendants. It is
    /// true in trusted kernel and prelude source and false at every ordinary
    /// environment or primary module root.
    pub fn kernel_intrinsics_are_visible(&self) -> bool {
        self.kernel_intrinsics_visible
    }
}

/// Append-only program inventory that gives semantic IDs their meaning.
#[derive(Debug, Eq, PartialEq)]
pub struct DeclarationIndex {
    program: SemanticProgramID,
    syntaxes: Vec<IndexedSyntax>,
    scopes: Vec<Scope>,
    bindings: Vec<DeclBinding>,
    environment_source_part_roles: Vec<Option<EnvironmentModuleSourcePartRole>>,
    environment_source_roles_by_source: HashMap<SourceID, EnvironmentModuleSourcePartRole>,
    contents: Vec<DeclContent>,
    implementation_bindings: Vec<DeclBindingID>,
    conformance_implementation_bindings: HashMap<ScopeID, Vec<DeclBindingID>>,
    substitution_environments: Vec<SubstitutionEnvironment>,
    substitution_environment_ids: HashMap<SubstitutionEnvironment, SubstitutionEnvironmentID>,
    kernel_scope: ScopeID,
    prelude_scope: ScopeID,
    module_scope: ScopeID,
    module_scopes: HashMap<ModuleID, ScopeID>,
    empty_substitutions: SubstitutionEnvironmentID,
}

impl DeclarationIndex {
    /// Allocates the empty lexical skeleton for one semantic program.
    ///
    /// Kernel declarations are intentionally absent. The bootstrap caller
    /// authenticates trusted syntax, binds primitive roles, checks every source
    /// callable signature, and only then binds the complete intrinsic registry.
    #[cfg(test)]
    pub(crate) fn new(program: SemanticProgramID) -> Self {
        let layout = SemanticModuleLayout::new(program, false, []);
        Self::new_with_module_layout(program, &layout)
    }

    /// Allocates module-owned root scopes for one complete semantic input.
    pub(crate) fn new_with_module_layout(
        program: SemanticProgramID,
        layout: &SemanticModuleLayout,
    ) -> Self {
        let empty_substitutions = SubstitutionEnvironmentID::new(program, 0);
        let mut substitution_environment_ids = HashMap::new();
        let previous = substitution_environment_ids
            .insert(SubstitutionEnvironment::Empty, empty_substitutions);
        debug_assert!(previous.is_none(), "the empty environment is inserted once");

        let mut index = Self {
            program,
            syntaxes: Vec::new(),
            scopes: Vec::new(),
            bindings: Vec::new(),
            environment_source_part_roles: Vec::new(),
            environment_source_roles_by_source: HashMap::new(),
            contents: Vec::new(),
            implementation_bindings: Vec::new(),
            conformance_implementation_bindings: HashMap::new(),
            substitution_environments: vec![SubstitutionEnvironment::Empty],
            substitution_environment_ids,
            kernel_scope: ScopeID::new(program, 0),
            prelude_scope: ScopeID::new(program, 0),
            module_scope: ScopeID::new(program, 0),
            module_scopes: HashMap::new(),
            empty_substitutions,
        };

        let kernel_scope = index.allocate_module_root_scope(layout.kernel, None, true);
        let prelude_scope = if let Some(prelude) = layout.prelude {
            index.allocate_module_root_scope(prelude, Some(kernel_scope), true)
        } else {
            index.allocate_scope_with_owner(layout.kernel, Some(kernel_scope), true)
        };
        for (_, module) in &layout.environment {
            index.allocate_module_root_scope(*module, Some(prelude_scope), false);
        }
        let module_scope =
            index.allocate_module_root_scope(layout.primary, Some(prelude_scope), false);
        index.kernel_scope = kernel_scope;
        index.prelude_scope = prelude_scope;
        index.module_scope = module_scope;

        index
    }

    /// Returns whether this inventory belongs to the given semantic revision.
    pub(crate) fn belongs_to_program(&self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the compiler-kernel scope enclosing the prelude.
    pub fn kernel_scope(&self) -> ScopeID {
        self.kernel_scope
    }

    /// Returns the Lace-prelude scope between the kernel and module scopes.
    pub fn prelude_scope(&self) -> ScopeID {
        self.prelude_scope
    }

    /// Returns the unordered declaration scope shared by this program's chunks.
    pub fn module_scope(&self) -> ScopeID {
        self.module_scope
    }

    /// Returns the root declaration scope of one known logical module.
    pub fn module_scope_for(&self, module: ModuleID) -> Option<ScopeID> {
        module
            .belongs_to(self.program)
            .then(|| self.module_scopes.get(&module).copied())
            .flatten()
    }

    /// Iterates named bindings declared directly in one scope in index order.
    ///
    /// The append-only binding arena is the authoritative declaration order;
    /// iterating it avoids depending on the hash-table order of [`Scope`]'s
    /// lookup buckets. Anonymous declarations and bindings inherited from a
    /// parent scope are deliberately absent.
    pub(crate) fn named_bindings_in_scope(
        &self,
        scope: ScopeID,
    ) -> impl Iterator<Item = (DeclBindingID, &DeclBinding)> {
        let scope_is_known = self.scope(scope).is_some();
        let program = self.program;

        self.bindings
            .iter()
            .enumerate()
            .filter(move |(_, binding)| {
                scope_is_known
                    && binding.containing_scope() == scope
                    && binding.name().text().is_some()
            })
            .map(move |(index, binding)| (DeclBindingID::new(program, index), binding))
    }

    /// Returns every anonymous implementation binding in source index order.
    ///
    /// This program-wide inventory includes both plain implementation blocks
    /// and conformance declarations. It exists for whole-program operations
    /// that must not depend on anonymous declarations entering lexical lookup.
    pub fn implementation_bindings(&self) -> &[DeclBindingID] {
        &self.implementation_bindings
    }

    /// Returns conformance candidates declared directly in one lexical scope.
    ///
    /// Plain implementation blocks are intentionally absent. Automatic
    /// conformance search consumes these direct-scope inventories from the
    /// selected provider-closure roots and then from nested lexical overlays
    /// within the use site's owning module. This inventory is independent of
    /// ordinary name lookup and does not make lexical parents into module
    /// imports.
    pub fn conformance_implementation_bindings_in_scope(&self, scope: ScopeID) -> &[DeclBindingID] {
        if self.scope(scope).is_none() {
            return &[];
        }

        self.conformance_implementation_bindings
            .get(&scope)
            .map(Vec::as_slice)
            .unwrap_or_default()
    }

    /// Returns an indexed syntax occurrence, rejecting IDs from another owner.
    pub fn syntax(&self, id: SyntaxID) -> Option<&IndexedSyntax> {
        id.belongs_to(self.program)
            .then(|| self.syntaxes.get(id.index()))
            .flatten()
    }

    /// Returns an indexed scope, rejecting IDs from another owner.
    pub fn scope(&self, id: ScopeID) -> Option<&Scope> {
        id.belongs_to(self.program)
            .then(|| self.scopes.get(id.index()))
            .flatten()
    }

    /// Returns an indexed logical binding, rejecting IDs from another owner.
    pub fn binding(&self, id: DeclBindingID) -> Option<&DeclBinding> {
        id.belongs_to(self.program)
            .then(|| self.bindings.get(id.index()))
            .flatten()
    }

    /// Returns indexed declaration content, rejecting IDs from another owner.
    pub fn content(&self, id: DeclContentID) -> Option<&DeclContent> {
        id.belongs_to(self.program)
            .then(|| self.contents.get(id.index()))
            .flatten()
    }

    /// Recovers the authoritative logical binding for one content layer.
    pub fn binding_for_content(&self, content: DeclContentID) -> Option<&DeclBinding> {
        let binding = self.content(content)?.binding();
        self.binding(binding)
    }

    /// Recovers the authoritative logical binding for a complete reference.
    pub fn binding_for_reference(&self, declaration: DeclRef) -> Option<&DeclBinding> {
        self.contains_reference(declaration)
            .then(|| self.binding_for_content(declaration.content()))
            .flatten()
    }

    /// Returns the full written declaration span, when syntax supplied one.
    pub fn declaration_span_for_binding(&self, binding: DeclBindingID) -> Option<Span> {
        let syntax = match self.binding(binding)?.origin() {
            DeclOrigin::Source(syntax)
            | DeclOrigin::Prelude(syntax)
            | DeclOrigin::Kernel(syntax)
            | DeclOrigin::Core(syntax)
            | DeclOrigin::TargetFacility(syntax) => syntax,
            DeclOrigin::Synthesized(_) => return None,
        };

        self.syntax(syntax).map(|syntax| syntax.origin().span())
    }

    /// Returns the best source anchor for a diagnostic about one binding.
    ///
    /// A synthesized binding first uses its explicit anchor and otherwise
    /// inherits its parent's anchor. Synthesized parents already inhabit this
    /// append-only index, so following the parent chain always moves toward an
    /// earlier binding and terminates.
    pub fn diagnostic_span_for_binding(&self, binding: DeclBindingID) -> Option<Span> {
        let binding_data = self.binding(binding)?;
        match binding_data.origin() {
            DeclOrigin::Synthesized(origin) => origin
                .diagnostic_anchor()
                .or_else(|| self.diagnostic_span_for_binding(origin.parent())),
            DeclOrigin::Source(_)
            | DeclOrigin::Prelude(_)
            | DeclOrigin::Kernel(_)
            | DeclOrigin::Core(_)
            | DeclOrigin::TargetFacility(_) => binding_data
                .name()
                .written_span()
                .or_else(|| self.declaration_span_for_binding(binding)),
        }
    }

    /// Returns an indexed specialization environment.
    pub fn substitution_environment(
        &self,
        id: SubstitutionEnvironmentID,
    ) -> Option<&SubstitutionEnvironment> {
        id.belongs_to(self.program)
            .then(|| self.substitution_environments.get(id.index()))
            .flatten()
    }

    /// Returns the number of canonical specialization environments allocated.
    ///
    /// The count includes the empty environment. It is primarily an observable
    /// interning invariant: repeated construction of the same frame does not
    /// increase this value.
    pub fn substitution_environment_count(&self) -> usize {
        self.substitution_environments.len()
    }

    /// Selects already-resolved declaration content under one environment.
    ///
    /// This operation only validates and records the two semantic identities.
    /// In particular, it does not interpret [`DeclContent::outer_content`] as a
    /// namespace relationship and does not search for members or wrapped
    /// content. Callers must first resolve the exact content layer they intend
    /// to select.
    pub fn select_content_under_substitutions(
        &self,
        content: DeclContentID,
        substitutions: SubstitutionEnvironmentID,
    ) -> Result<DeclRef, DeclarationSelectionError> {
        if self.content(content).is_none() {
            return Err(DeclarationSelectionError::UnknownContent { content });
        }
        if self.substitution_environment(substitutions).is_none() {
            return Err(DeclarationSelectionError::UnknownSubstitutionEnvironment {
                environment: substitutions,
            });
        }

        Ok(DeclRef::new(content, substitutions))
    }

    /// Validates one exact inner-struct selection for canonical type interning.
    ///
    /// This is the sole bridge from the declaration graph to nominal applied
    /// type identity. A generic inner layer is valid only beneath the frame for
    /// its own wrapper; a direct inner layer is valid only in the empty
    /// environment. The check deliberately does not infer or search for either
    /// identity, because specialization must have selected both before any type
    /// interner mutation occurs.
    pub(crate) fn select_struct_type(
        &self,
        structure: StructID,
        declaration: DeclRef,
    ) -> Result<StructTypeSelection, DeclarationSelectionError> {
        let content = self.content(declaration.content()).ok_or(
            DeclarationSelectionError::UnknownContent {
                content: declaration.content(),
            },
        )?;
        let environment = self
            .substitution_environment(declaration.substitutions())
            .ok_or(DeclarationSelectionError::UnknownSubstitutionEnvironment {
                environment: declaration.substitutions(),
            })?;
        let DeclContentKind::Struct(data) = content.kind() else {
            return Err(DeclarationSelectionError::ExpectedStructContent {
                structure,
                declaration,
            });
        };
        if data.struct_id() != structure {
            return Err(DeclarationSelectionError::ExpectedStructContent {
                structure,
                declaration,
            });
        }

        let application = match content.outer_content() {
            None if environment.is_empty() => None,
            None => {
                return Err(DeclarationSelectionError::UnexpectedStructSpecialization {
                    declaration,
                });
            }
            Some(generic_content) => {
                let Some(DeclContentKind::Generic(generic)) =
                    self.content(generic_content).map(DeclContent::kind)
                else {
                    return Err(DeclarationSelectionError::MissingStructSpecialization {
                        declaration,
                    });
                };
                let expected_generic = environment.parent().map(|parent| {
                    debug_assert_eq!(generic.inner_content(), declaration.content());
                    DeclRef::new(generic_content, parent)
                });
                if generic.inner_content() != declaration.content()
                    || environment.generic() != expected_generic
                {
                    return Err(DeclarationSelectionError::MissingStructSpecialization {
                        declaration,
                    });
                }
                Some(StructTypeApplicationSelection {
                    generic: expected_generic
                        .expect("a generic struct environment always retains its parent"),
                    arguments: environment.arguments().into(),
                })
            }
        };

        Ok(StructTypeSelection {
            structure,
            declaration,
            application,
        })
    }

    /// Validates one exact inner-enum selection for canonical type interning.
    pub(crate) fn select_enum_type(
        &self,
        enumeration: EnumID,
        declaration: DeclRef,
    ) -> Result<EnumTypeSelection, DeclarationSelectionError> {
        let content = self.content(declaration.content()).ok_or(
            DeclarationSelectionError::UnknownContent {
                content: declaration.content(),
            },
        )?;
        let environment = self
            .substitution_environment(declaration.substitutions())
            .ok_or(DeclarationSelectionError::UnknownSubstitutionEnvironment {
                environment: declaration.substitutions(),
            })?;
        let DeclContentKind::Enum(data) = content.kind() else {
            return Err(DeclarationSelectionError::ExpectedEnumContent {
                enumeration,
                declaration,
            });
        };
        if data.enum_id() != enumeration {
            return Err(DeclarationSelectionError::ExpectedEnumContent {
                enumeration,
                declaration,
            });
        }
        let application = match content.outer_content() {
            None if environment.is_empty() => None,
            None => {
                return Err(DeclarationSelectionError::UnexpectedEnumSpecialization {
                    declaration,
                });
            }
            Some(generic_content) => {
                let Some(DeclContentKind::Generic(generic)) =
                    self.content(generic_content).map(DeclContent::kind)
                else {
                    return Err(DeclarationSelectionError::MissingEnumSpecialization {
                        declaration,
                    });
                };
                let expected_generic = environment.parent().map(|parent| {
                    debug_assert_eq!(generic.inner_content(), declaration.content());
                    DeclRef::new(generic_content, parent)
                });
                if generic.inner_content() != declaration.content()
                    || environment.generic() != expected_generic
                {
                    return Err(DeclarationSelectionError::MissingEnumSpecialization {
                        declaration,
                    });
                }
                Some(EnumTypeApplicationSelection {
                    generic: expected_generic
                        .expect("a generic enum environment always retains its parent"),
                    arguments: environment.arguments().into(),
                })
            }
        };

        Ok(EnumTypeSelection {
            enumeration,
            declaration,
            application,
        })
    }

    /// Returns the canonical environment containing no generic substitutions.
    ///
    /// Compile-time normalization starts from this environment before later
    /// specialization work appends program-owned argument frames. Keeping the
    /// identity on the declaration index ensures that even an empty environment
    /// cannot be mistaken for one owned by another checked program.
    pub(crate) fn empty_substitutions(&self) -> SubstitutionEnvironmentID {
        self.empty_substitutions
    }

    /// Returns whether a complete declaration reference resolves in this index.
    ///
    /// Checking both halves matters: owner equality alone does not prove that a
    /// fabricated arena index exists, and a declaration reference is meaningful
    /// only when both its selected content and substitution environment resolve.
    pub(crate) fn contains_reference(&self, declaration: DeclRef) -> bool {
        self.content(declaration.content()).is_some()
            && self
                .substitution_environment(declaration.substitutions())
                .is_some()
    }

    /// Returns the canonical argument bound to an exact generic parameter.
    ///
    /// `parameter` identifies both the parameter content and the environment in
    /// which its owning generic was selected. The search walks outward from
    /// `active_environment` and matches that exact owner reference before using
    /// the parameter's ordinal. Source names never participate. This makes an
    /// outer parameter available beneath nested specializations without
    /// allowing a same-named inner binder to capture it.
    pub(crate) fn substitution_for_generic_parameter(
        &self,
        active_environment: SubstitutionEnvironmentID,
        parameter: DeclRef,
    ) -> Result<Option<&CompileTimeNormalForm>, SubstitutionEnvironmentError> {
        if !self.contains_reference(parameter) {
            return Err(SubstitutionEnvironmentError::UnknownParameterReference { parameter });
        }

        let parameter_content = self
            .content(parameter.content())
            .expect("contains_reference validated the parameter content");
        let DeclContentKind::GenericParameter(parameter_kind) = parameter_content.kind() else {
            return Err(
                SubstitutionEnvironmentError::ExpectedGenericParameterContent { parameter },
            );
        };
        let exact_generic =
            DeclRef::new(parameter_kind.generic_content(), parameter.substitutions());

        let mut current = active_environment;
        loop {
            let environment = self.substitution_environment(current).ok_or(
                SubstitutionEnvironmentError::UnknownEnvironment {
                    environment: current,
                },
            )?;

            match environment {
                SubstitutionEnvironment::Empty => return Ok(None),
                SubstitutionEnvironment::Frame {
                    parent,
                    generic,
                    arguments,
                    ..
                } => {
                    // Every frame passes these checks before it reaches either
                    // arena or interning map. Keep assertions near the lookup
                    // that relies on them so representation drift fails loudly.
                    debug_assert_eq!(generic.substitutions(), *parent);
                    debug_assert!(matches!(
                        self.content(generic.content()).map(DeclContent::kind),
                        Some(DeclContentKind::Generic(_))
                    ));

                    if *generic == exact_generic {
                        return Ok(Some(arguments.get(parameter_kind.ordinal()).expect(
                            "an interned frame has one argument per generic parameter",
                        )));
                    }
                    current = *parent;
                }
            }
        }
    }

    /// Interns one fully validated generic application as a persistent frame.
    ///
    /// The semantic specialization layer must normalize arguments and verify
    /// their parameter types before calling this final storage operation. This
    /// method enforces the declaration-side invariants: `generic` must select a
    /// generic content layer, its environment is the new frame's parent, and
    /// the argument list must have exactly the binder's arity.
    ///
    /// Validation and the canonical-map lookup precede every mutation. A
    /// rejected request therefore cannot leave either storage structure partly
    /// updated, while an equivalent request returns the existing identity.
    pub(crate) fn intern_substitution_environment(
        &mut self,
        generic: DeclRef,
        arguments: Box<[CompileTimeNormalForm]>,
        evidence: Box<[ConformanceEvidence]>,
    ) -> Result<SubstitutionEnvironmentID, SubstitutionEnvironmentError> {
        if !self.contains_reference(generic) {
            return Err(SubstitutionEnvironmentError::UnknownGenericReference { generic });
        }

        let generic_content = self
            .content(generic.content())
            .expect("contains_reference validated the generic content");
        let DeclContentKind::Generic(generic_kind) = generic_content.kind() else {
            return Err(SubstitutionEnvironmentError::ExpectedGenericContent { generic });
        };
        let expected = generic_kind.parameters().len();
        let actual = arguments.len();
        if actual != expected {
            return Err(SubstitutionEnvironmentError::WrongArgumentCount {
                generic,
                expected,
                actual,
            });
        }
        self.validate_substitution_evidence(&evidence)?;

        let environment = SubstitutionEnvironment::Frame {
            parent: generic.substitutions(),
            generic,
            arguments,
            evidence,
        };
        if let Some(existing) = self.substitution_environment_ids.get(&environment) {
            return Ok(*existing);
        }

        // All fallible validation is complete. The append occurs first so an
        // ID in the map always names an initialized arena element; insertion
        // cannot fail and the absence of a prior key was checked above.
        let id = SubstitutionEnvironmentID::new(self.program, self.substitution_environments.len());
        self.substitution_environments.push(environment.clone());
        let previous = self.substitution_environment_ids.insert(environment, id);
        debug_assert!(
            previous.is_none(),
            "the canonical-map lookup found no frame"
        );

        Ok(id)
    }

    /// Validates evidence identities without allocating a specialization frame.
    ///
    /// Requirement arity and proposition agreement belong to the semantic
    /// specialization plan. This declaration-side boundary checks the facts it
    /// owns: every identity comes from this program, and an abstract slot names
    /// actual generic content rather than an arbitrary declaration reference.
    pub(crate) fn validate_substitution_evidence(
        &self,
        evidence: &[ConformanceEvidence],
    ) -> Result<(), SubstitutionEnvironmentError> {
        for (evidence_index, evidence) in evidence.iter().copied().enumerate() {
            match evidence {
                ConformanceEvidence::Abstract(requirement) => {
                    let generic = requirement.generic();
                    if !generic.content().belongs_to(self.program)
                        || !generic.substitutions().belongs_to(self.program)
                    {
                        return Err(SubstitutionEnvironmentError::ForeignConformanceEvidence {
                            evidence_index,
                        });
                    }
                    let Some(content) = self.content(generic.content()) else {
                        return Err(
                            SubstitutionEnvironmentError::UnknownAbstractRequirementGeneric {
                                requirement,
                            },
                        );
                    };
                    if self
                        .substitution_environment(generic.substitutions())
                        .is_none()
                    {
                        return Err(
                            SubstitutionEnvironmentError::UnknownAbstractRequirementGeneric {
                                requirement,
                            },
                        );
                    }
                    if !matches!(content.kind(), DeclContentKind::Generic(_)) {
                        return Err(
                            SubstitutionEnvironmentError::ExpectedAbstractRequirementGeneric {
                                requirement,
                            },
                        );
                    }
                }
                ConformanceEvidence::Concrete(witness) => {
                    if !witness.belongs_to(self.program) {
                        return Err(SubstitutionEnvironmentError::ForeignConformanceEvidence {
                            evidence_index,
                        });
                    }
                }
            }
        }

        Ok(())
    }

    /// Looks up one name from a lexical scope.
    ///
    /// Lookup stops at the nearest scope containing the name.  Scope distance
    /// therefore controls visibility, not overload ranking.  All declarations
    /// in the selected visible bucket remain explicit candidates. Compiler
    /// kernel intrinsics are visible only to kernel and embedded-prelude
    /// scopes; entering an ordinary environment or primary module hides them
    /// without hiding the kernel's ordinary language declarations.
    pub fn lookup(&self, starting_scope: ScopeID, name: &str) -> NameLookup {
        let kernel_intrinsics_are_visible = self.kernel_intrinsics_are_visible_from(starting_scope);
        let mut scope_id = Some(starting_scope);

        while let Some(current_scope_id) = scope_id {
            let Some(scope) = self.scope(current_scope_id) else {
                return NameLookup::NotFound;
            };

            if let Some(bindings) = scope.names.get(name) {
                let candidates = bindings
                    .iter()
                    .filter(|binding_id| {
                        kernel_intrinsics_are_visible
                            || !self.binding_is_kernel_intrinsic(**binding_id)
                    })
                    .map(|binding_id| LookupCandidate {
                        declaration: self.reference_to_binding(*binding_id),
                        contributing_scope: current_scope_id,
                    })
                    .collect::<Vec<_>>();

                if !candidates.is_empty() {
                    return match candidates.as_slice() {
                        [] => unreachable!("the visible candidate bucket is nonempty"),
                        [candidate] => NameLookup::Unique(*candidate),
                        _ => NameLookup::Overloaded(OverloadSet { candidates }),
                    };
                }
            }

            scope_id = scope.parent;
        }

        NameLookup::NotFound
    }

    /// Reports whether lexical lookup begins where kernel intrinsics are visible.
    ///
    /// Kernel and prelude descendants inherit visibility; every ordinary
    /// environment or primary module root explicitly turns it off. The scopes
    /// otherwise share normal lexical inheritance, so this boundary is about
    /// authenticated declaration identity rather than a prefix such as `__`.
    fn kernel_intrinsics_are_visible_from(&self, starting_scope: ScopeID) -> bool {
        self.scope(starting_scope)
            .is_some_and(Scope::kernel_intrinsics_are_visible)
    }

    fn binding_is_kernel_intrinsic(&self, binding: DeclBindingID) -> bool {
        let Some(binding) = self.binding(binding) else {
            return false;
        };
        let Some(content) = self.content(binding.outermost_content()) else {
            return false;
        };
        matches!(content.kind(), DeclContentKind::KernelIntrinsic(_))
    }

    /// Indexes one enum name and optional telescope into an explicit scope.
    ///
    /// Cases remain owner-qualified enum members and never become lexical
    /// declaration bindings.
    pub(crate) fn index_enum_in_domain(
        &mut self,
        domain: DeclarationSyntaxDomain,
        code_block_index: usize,
        declaration_scope: ScopeID,
        enumeration: EnumID,
        syntax: &EnumDeclarationSyntax,
    ) -> IndexedEnumDeclaration {
        assert!(
            self.scope(declaration_scope).is_some(),
            "an enum requires an indexed same-program containing scope"
        );
        assert!(
            enumeration.belongs_to(self.program),
            "an enum declaration requires a same-program nominal identity"
        );

        let site = SyntaxDeclarationSite::new(domain, code_block_index, declaration_scope);
        let module = self
            .scope(declaration_scope)
            .expect("an enum syntax site retains its declaration scope")
            .owning_module();
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index,
                span: syntax.span(),
            },
            kind: IndexedSyntaxKind::EnumDeclaration,
        });

        let binding = DeclBindingID::new(self.program, self.bindings.len());
        let parameter_syntax = syntax
            .generic_parameters()
            .map(GenericParameterClauseSyntax::parameters)
            .unwrap_or_default();
        let parameter_binding_start = self.bindings.len() + 1;
        let parameter_bindings = (0..parameter_syntax.len())
            .map(|ordinal| DeclBindingID::new(self.program, parameter_binding_start + ordinal))
            .collect::<Vec<_>>();
        let generic_content = syntax
            .generic_parameters()
            .map(|_| DeclContentID::new(self.program, self.contents.len()));
        let parameter_content_start = self.contents.len() + usize::from(generic_content.is_some());
        let parameter_contents = (0..parameter_syntax.len())
            .map(|ordinal| DeclContentID::new(self.program, parameter_content_start + ordinal))
            .collect::<Vec<_>>();
        let content = DeclContentID::new(
            self.program,
            parameter_content_start + parameter_syntax.len(),
        );

        // Each annotation sees only the preceding telescope prefix. The final
        // scope is retained for checking every case payload under all binders.
        let mut annotation_scope = declaration_scope;
        let mut indexed_parameter_bindings = Vec::with_capacity(parameter_syntax.len());
        let mut indexed_parameter_contents = Vec::with_capacity(parameter_syntax.len());
        for (ordinal, parameter) in parameter_syntax.iter().enumerate() {
            let parameter_syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
            let visible_scope = self.allocate_scope(Some(annotation_scope));
            self.syntaxes.push(IndexedSyntax {
                origin: SourceSyntaxOrigin {
                    code_block_index,
                    span: parameter.span(),
                },
                kind: IndexedSyntaxKind::GenericParameter,
            });
            indexed_parameter_bindings.push(DeclBinding {
                origin: site.origin(parameter_syntax_id),
                module,
                name: DeclName::named(parameter.name().text(), Some(parameter.name().span())),
                containing_scope: visible_scope,
                outermost_content: parameter_contents[ordinal],
            });
            indexed_parameter_contents.push(DeclContent {
                binding: parameter_bindings[ordinal],
                outer_content: None,
                kind: DeclContentKind::GenericParameter(GenericParameterDeclContent {
                    generic_content: generic_content
                        .expect("an enum parameter requires generic wrapper content"),
                    ordinal,
                    annotation_scope,
                }),
            });
            annotation_scope = visible_scope;
        }
        let signature_scope = annotation_scope;
        let exposed_content = generic_content.unwrap_or(content);
        self.bindings.push(DeclBinding {
            origin: site.origin(syntax_id),
            module,
            name: DeclName::named(syntax.name().text(), Some(syntax.name().span())),
            containing_scope: declaration_scope,
            outermost_content: exposed_content,
        });
        self.bindings.extend(indexed_parameter_bindings);
        if let Some(generic_content) = generic_content {
            self.contents.push(DeclContent {
                binding,
                outer_content: None,
                kind: DeclContentKind::Generic(GenericDeclContent {
                    parameters: parameter_bindings.clone(),
                    parameter_scope: signature_scope,
                    inner_content: content,
                }),
            });
            debug_assert_eq!(self.contents.len() - 1, generic_content.index());
        }
        self.contents.extend(indexed_parameter_contents);
        self.contents.push(DeclContent {
            binding,
            outer_content: generic_content,
            kind: DeclContentKind::Enum(EnumDeclContent { enumeration }),
        });
        self.insert_binding_into_scope(binding);
        for parameter in &parameter_bindings {
            self.insert_binding_into_scope(*parameter);
        }

        IndexedEnumDeclaration {
            syntax: syntax_id,
            binding,
            content,
            generic_content,
            signature_scope,
        }
    }

    /// Registers one enum-case leaf occurrence without a lexical binding.
    pub(crate) fn register_enum_case_syntax(
        &mut self,
        code_block_index: usize,
        case: &EnumCaseDeclarationSyntax,
    ) -> SyntaxID {
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index,
                span: case.span(),
            },
            kind: IndexedSyntaxKind::EnumCaseDeclaration,
        });
        syntax_id
    }

    /// Looks up one name without consulting any enclosing lexical scope.
    ///
    /// This is raw declaration-scope inspection, not ordinary source name
    /// resolution: it deliberately does not apply the inherited visibility
    /// policy that hides kernel intrinsics inside ordinary source modules.
    ///
    /// Implementation requirement matching uses this operation to distinguish
    /// declarations supplied by the implementation body from declarations
    /// merely visible in its surrounding context. As with ordinary lookup,
    /// bucket order is deterministic but carries no overload priority.
    pub fn lookup_direct(&self, scope: ScopeID, name: &str) -> NameLookup {
        let Some(scope_data) = self.scope(scope) else {
            return NameLookup::NotFound;
        };
        let Some(bindings) = scope_data.names.get(name) else {
            return NameLookup::NotFound;
        };
        let candidates = bindings
            .iter()
            .map(|binding_id| LookupCandidate {
                declaration: self.reference_to_binding(*binding_id),
                contributing_scope: scope,
            })
            .collect::<Vec<_>>();

        match candidates.as_slice() {
            [] => NameLookup::NotFound,
            [candidate] => NameLookup::Unique(*candidate),
            _ => NameLookup::Overloaded(OverloadSet { candidates }),
        }
    }

    /// Looks up only declarations published by an exact module root.
    ///
    /// Same-module checking deliberately uses [`Self::lookup_direct`] and sees
    /// every source part. Qualified client lookup uses this projection so a
    /// private declaration never enters an overload set or diagnostic candidate
    /// list in the first place.
    pub fn lookup_exported_direct(&self, scope: ScopeID, name: &str) -> NameLookup {
        let Some(scope_data) = self.scope(scope) else {
            return NameLookup::NotFound;
        };
        let Some(bindings) = scope_data.names.get(name) else {
            return NameLookup::NotFound;
        };
        let candidates = bindings
            .iter()
            .filter(|binding| self.binding_is_exported(**binding))
            .map(|binding_id| LookupCandidate {
                declaration: self.reference_to_binding(*binding_id),
                contributing_scope: scope,
            })
            .collect::<Vec<_>>();

        match candidates.as_slice() {
            [] => NameLookup::NotFound,
            [candidate] => NameLookup::Unique(*candidate),
            _ => NameLookup::Overloaded(OverloadSet { candidates }),
        }
    }

    /// Marks declarations allocated since `start` as one environment source part.
    ///
    /// The range boundary is captured immediately around indexing one physical
    /// chunk. This keeps publication orthogonal to declaration kind and also
    /// covers synthesized children allocated beneath a private declaration.
    pub(crate) fn mark_environment_bindings_since(
        &mut self,
        start: usize,
        role: EnvironmentModuleSourcePartRole,
    ) {
        assert!(start <= self.bindings.len());
        self.environment_source_part_roles
            .resize(self.bindings.len(), None);
        for slot in &mut self.environment_source_part_roles[start..] {
            assert!(
                slot.is_none(),
                "one binding belongs to one physical source part"
            );
            *slot = Some(role);
        }
    }

    /// Returns the environment source-part provenance of one declaration.
    pub fn environment_source_part_role(
        &self,
        binding: DeclBindingID,
    ) -> Option<EnvironmentModuleSourcePartRole> {
        self.environment_source_part_roles
            .get(binding.index())
            .copied()
            .flatten()
            .or_else(|| {
                self.declaration_span_for_binding(binding)
                    .and_then(|span| {
                        self.environment_source_roles_by_source
                            .get(&span.source_id())
                    })
                    .copied()
            })
    }

    /// Returns the next binding ordinal for a physical-chunk range boundary.
    pub(crate) fn binding_count(&self) -> usize {
        self.bindings.len()
    }

    /// Registers physical source identity before any deferred indexer sees it.
    pub(crate) fn register_environment_source_part(
        &mut self,
        source: SourceID,
        role: EnvironmentModuleSourcePartRole,
    ) {
        let previous = self.environment_source_roles_by_source.insert(source, role);
        assert!(
            previous.is_none() || previous == Some(role),
            "one physical source cannot carry two environment part roles",
        );
    }

    /// Returns the declarations published from one exact module root.
    pub(crate) fn exported_declarations_in_scope(&self, scope: ScopeID) -> Box<[DeclRef]> {
        self.bindings
            .iter()
            .enumerate()
            .filter_map(|(index, binding)| {
                let id = DeclBindingID::new(self.program, index);
                (binding.containing_scope() == scope && self.binding_is_exported(id))
                    .then(|| self.reference_to_binding(id))
            })
            .collect::<Vec<_>>()
            .into_boxed_slice()
    }

    fn binding_is_exported(&self, binding: DeclBindingID) -> bool {
        self.environment_source_part_role(binding)
            != Some(EnvironmentModuleSourcePartRole::PrivateImplementation)
    }

    /// Indexes a source struct in the program module scope.
    ///
    #[allow(
        dead_code,
        reason = "module-scope convenience remains a focused declaration-index test seam"
    )]
    pub(crate) fn index_struct(
        &mut self,
        code_block_index: usize,
        structure: StructID,
        syntax: &StructDeclarationSyntax,
    ) -> IndexedStructDeclaration {
        self.index_struct_in_scope(code_block_index, self.module_scope, structure, syntax)
    }

    /// Indexes a source struct directly into an explicit containing scope.
    ///
    /// This operation introduces only the nominal type name. Stored fields
    /// remain owner-qualified struct members and never enter lexical lookup.
    ///
    pub(crate) fn index_struct_in_scope(
        &mut self,
        code_block_index: usize,
        declaration_scope: ScopeID,
        structure: StructID,
        syntax: &StructDeclarationSyntax,
    ) -> IndexedStructDeclaration {
        self.index_struct_in_domain(
            DeclarationSyntaxDomain::Source,
            code_block_index,
            declaration_scope,
            structure,
            syntax,
        )
    }

    /// Indexes a struct from an explicit syntax domain and containing scope.
    ///
    /// The caller allocates the nominal struct identity before declaration
    /// indexing. This operation publishes the source identity through an
    /// ordinary named declaration and, when needed, one generic wrapper.
    /// Canonical checked types are formed later from exact declaration
    /// selections; stored fields never become lexical bindings.
    ///
    pub(crate) fn index_struct_in_domain(
        &mut self,
        domain: DeclarationSyntaxDomain,
        code_block_index: usize,
        declaration_scope: ScopeID,
        structure: StructID,
        syntax: &StructDeclarationSyntax,
    ) -> IndexedStructDeclaration {
        assert!(
            self.scope(declaration_scope).is_some(),
            "a struct requires an indexed same-program containing scope"
        );
        assert!(
            structure.belongs_to(self.program),
            "a struct declaration requires a same-program nominal identity"
        );
        self.index_struct_at_site(
            SyntaxDeclarationSite::new(domain, code_block_index, declaration_scope),
            structure,
            syntax,
        )
    }

    /// Indexes one nominal struct binding at an already validated syntax site.
    ///
    fn index_struct_at_site(
        &mut self,
        site: SyntaxDeclarationSite,
        structure: StructID,
        syntax: &StructDeclarationSyntax,
    ) -> IndexedStructDeclaration {
        let module = self
            .scope(site.declaration_scope())
            .expect("a struct syntax site retains its declaration scope")
            .owning_module();
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: site.code_block_index(),
                span: syntax.span(),
            },
            kind: IndexedSyntaxKind::StructDeclaration,
        });

        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let parameter_syntax = syntax
            .generic_parameters()
            .map(GenericParameterClauseSyntax::parameters)
            .unwrap_or_default();
        let parameter_binding_start = self.bindings.len() + 1;
        let parameter_bindings = (0..parameter_syntax.len())
            .map(|ordinal| DeclBindingID::new(self.program, parameter_binding_start + ordinal))
            .collect::<Vec<_>>();
        let generic_content_id = syntax
            .generic_parameters()
            .map(|_| DeclContentID::new(self.program, self.contents.len()));
        let parameter_content_start =
            self.contents.len() + usize::from(generic_content_id.is_some());
        let parameter_contents = (0..parameter_syntax.len())
            .map(|ordinal| DeclContentID::new(self.program, parameter_content_start + ordinal))
            .collect::<Vec<_>>();
        let content_id = DeclContentID::new(
            self.program,
            parameter_content_start + parameter_syntax.len(),
        );

        // Struct telescopes obey the same ordered-prefix visibility rule as
        // function telescopes. Every parameter annotation retains the scope
        // before its own binding, and the completed scope checks every field.
        let mut annotation_scope = site.declaration_scope();
        let mut indexed_parameter_bindings = Vec::with_capacity(parameter_syntax.len());
        let mut indexed_parameter_contents = Vec::with_capacity(parameter_syntax.len());
        for (ordinal, parameter) in parameter_syntax.iter().enumerate() {
            let parameter_syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
            let visible_scope = self.allocate_scope(Some(annotation_scope));
            self.syntaxes.push(IndexedSyntax {
                origin: SourceSyntaxOrigin {
                    code_block_index: site.code_block_index(),
                    span: parameter.span(),
                },
                kind: IndexedSyntaxKind::GenericParameter,
            });
            indexed_parameter_bindings.push(DeclBinding {
                origin: site.origin(parameter_syntax_id),
                module,
                name: DeclName::named(parameter.name().text(), Some(parameter.name().span())),
                containing_scope: visible_scope,
                outermost_content: parameter_contents[ordinal],
            });
            indexed_parameter_contents.push(DeclContent {
                binding: parameter_bindings[ordinal],
                outer_content: None,
                kind: DeclContentKind::GenericParameter(GenericParameterDeclContent {
                    generic_content: generic_content_id
                        .expect("a struct parameter requires generic wrapper content"),
                    ordinal,
                    annotation_scope,
                }),
            });
            annotation_scope = visible_scope;
        }
        let signature_scope = annotation_scope;
        let exposed_content = generic_content_id.unwrap_or(content_id);

        self.bindings.push(DeclBinding {
            origin: site.origin(syntax_id),
            module,
            name: DeclName::named(syntax.name().text(), Some(syntax.name().span())),
            containing_scope: site.declaration_scope(),
            outermost_content: exposed_content,
        });
        self.bindings.extend(indexed_parameter_bindings);
        if let Some(generic_content_id) = generic_content_id {
            self.contents.push(DeclContent {
                binding: binding_id,
                outer_content: None,
                kind: DeclContentKind::Generic(GenericDeclContent {
                    parameters: parameter_bindings.clone(),
                    parameter_scope: signature_scope,
                    inner_content: content_id,
                }),
            });
            debug_assert_eq!(self.contents.len() - 1, generic_content_id.index());
        }
        self.contents.extend(indexed_parameter_contents);
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: generic_content_id,
            kind: DeclContentKind::Struct(StructDeclContent { structure }),
        });
        self.insert_binding_into_scope(binding_id);
        for parameter in &parameter_bindings {
            self.insert_binding_into_scope(*parameter);
        }

        IndexedStructDeclaration {
            syntax: syntax_id,
            binding: binding_id,
            content: content_id,
            generic_content: generic_content_id,
            signature_scope,
        }
    }

    /// Registers one stored-field syntax occurrence without a lexical binding.
    ///
    /// The caller supplies the code block that contains the field because a
    /// field-position scrap expansion can place the occurrence in a different
    /// block from its owning struct declaration. The returned syntax identity
    /// preserves that exact origin for the struct store and diagnostics.
    ///
    pub(crate) fn register_stored_field_syntax(
        &mut self,
        code_block_index: usize,
        field: &StoredFieldDeclarationSyntax,
    ) -> SyntaxID {
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index,
                span: field.span(),
            },
            kind: IndexedSyntaxKind::StoredFieldDeclaration,
        });
        syntax_id
    }

    #[allow(
        dead_code,
        reason = "module-scope convenience remains a focused declaration-index test seam"
    )]
    pub(crate) fn index_function(
        &mut self,
        code_block_index: usize,
        function: &FunctionDeclarationSyntax,
    ) -> IndexedFunctionDeclaration {
        self.index_function_in_scope(code_block_index, self.module_scope, function)
    }

    /// Indexes a source function directly into an explicit containing scope.
    ///
    /// Module declarations use [`Self::index_function`]. Implementation bodies
    /// use this entry point so their members receive ordinary declaration
    /// identities without being accidentally promoted to module scope.
    pub(crate) fn index_function_in_scope(
        &mut self,
        code_block_index: usize,
        declaration_scope: ScopeID,
        function: &FunctionDeclarationSyntax,
    ) -> IndexedFunctionDeclaration {
        self.index_function_in_domain(
            DeclarationSyntaxDomain::Source,
            code_block_index,
            declaration_scope,
            function,
        )
    }

    /// Indexes a function from an explicit syntax domain and containing scope.
    ///
    /// The embedded prelude and ordinary source modules share the complete
    /// declaration-graph construction. Selecting a domain here changes only
    /// the provenance assigned to written syntax; compiler-synthesized binders
    /// retain their own explicit origins.
    pub(crate) fn index_function_in_domain(
        &mut self,
        domain: DeclarationSyntaxDomain,
        code_block_index: usize,
        declaration_scope: ScopeID,
        function: &FunctionDeclarationSyntax,
    ) -> IndexedFunctionDeclaration {
        assert!(
            self.scope(declaration_scope).is_some(),
            "a function requires an indexed same-program containing scope"
        );
        self.index_function_at_site(
            SyntaxDeclarationSite::new(domain, code_block_index, declaration_scope),
            function,
        )
    }

    fn index_function_at_site(
        &mut self,
        site: SyntaxDeclarationSite,
        function: &FunctionDeclarationSyntax,
    ) -> IndexedFunctionDeclaration {
        let code_block_index = site.code_block_index();
        let declaration_scope = site.declaration_scope();
        let module = self
            .scope(declaration_scope)
            .expect("a function syntax site retains its declaration scope")
            .owning_module();
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index,
                span: function.span(),
            },
            kind: IndexedSyntaxKind::FunctionDeclaration,
        });

        let function_binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let origin = site.origin(syntax_id);

        // Every identity is selected before any table is extended, so all
        // ownership edges can be installed in their final form. Written
        // generic parameters form the telescope prefix. Each direct
        // argument-position `some` then contributes a distinct anonymous
        // parameter in runtime-parameter order. Both forms share the existing
        // generic layer; the surface sugar never creates a competing kind of
        // declaration or type.
        let written_generic_parameter_syntax = function
            .generic_parameters()
            .map(|parameters| parameters.parameters())
            .unwrap_or_default();
        let runtime_parameter_syntax = function.parameters().parameters();
        let opaque_parameter_occurrences = runtime_parameter_syntax
            .iter()
            .enumerate()
            .filter_map(|(parameter_ordinal, parameter)| {
                let ExpressionSyntax::Some(some) = parameter.type_expression()?.unparenthesized()
                else {
                    return None;
                };
                Some((parameter_ordinal, some.span()))
            })
            .collect::<Vec<_>>();
        let has_generic_layer =
            function.generic_parameters().is_some() || !opaque_parameter_occurrences.is_empty();
        let generic_layer_count = usize::from(has_generic_layer);
        let written_generic_parameter_count = written_generic_parameter_syntax.len();
        let generic_parameter_count =
            written_generic_parameter_count + opaque_parameter_occurrences.len();
        let runtime_parameter_count = runtime_parameter_syntax.len();
        let generic_binding_start = self.bindings.len() + 1;
        let runtime_binding_start = generic_binding_start + generic_parameter_count;
        let generic_parameter_bindings = (0..generic_parameter_count)
            .map(|ordinal| DeclBindingID::new(self.program, generic_binding_start + ordinal))
            .collect::<Vec<_>>();
        let runtime_parameter_bindings = (0..runtime_parameter_count)
            .map(|ordinal| DeclBindingID::new(self.program, runtime_binding_start + ordinal))
            .collect::<Vec<_>>();
        let generic_content_id =
            has_generic_layer.then(|| DeclContentID::new(self.program, self.contents.len()));
        let generic_parameter_content_start = self.contents.len() + generic_layer_count;
        let generic_parameter_contents = (0..generic_parameter_count)
            .map(|ordinal| {
                DeclContentID::new(self.program, generic_parameter_content_start + ordinal)
            })
            .collect::<Vec<_>>();
        let mut opaque_type_parameter_bindings = vec![None; runtime_parameter_count];
        for (opaque_ordinal, (parameter_ordinal, _)) in
            opaque_parameter_occurrences.iter().enumerate()
        {
            opaque_type_parameter_bindings[*parameter_ordinal] =
                Some(generic_parameter_bindings[written_generic_parameter_count + opaque_ordinal]);
        }
        let function_content_id = DeclContentID::new(
            self.program,
            generic_parameter_content_start + generic_parameter_count,
        );
        let runtime_parameter_content_start = function_content_id.index() + 1;
        let runtime_parameter_contents = (0..runtime_parameter_count)
            .map(|ordinal| {
                DeclContentID::new(self.program, runtime_parameter_content_start + ordinal)
            })
            .collect::<Vec<_>>();

        // Generic parameters become visible one at a time. Each annotation
        // therefore retains the prefix scope before its own binding, while the
        // signature scope after the loop contains the complete telescope.
        let mut annotation_scope = declaration_scope;
        let mut indexed_generic_parameter_bindings = Vec::with_capacity(generic_parameter_count);
        let mut indexed_generic_parameter_contents = Vec::with_capacity(generic_parameter_count);

        for (ordinal, parameter) in written_generic_parameter_syntax.iter().enumerate() {
            let parameter_syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
            let parameter_origin = site.origin(parameter_syntax_id);
            let parameter_binding_id = generic_parameter_bindings[ordinal];
            let parameter_content_id = generic_parameter_contents[ordinal];
            let visible_scope = self.allocate_scope(Some(annotation_scope));

            self.syntaxes.push(IndexedSyntax {
                origin: SourceSyntaxOrigin {
                    code_block_index,
                    span: parameter.span(),
                },
                kind: IndexedSyntaxKind::GenericParameter,
            });
            indexed_generic_parameter_bindings.push(DeclBinding {
                origin: parameter_origin,
                module,
                name: DeclName::named(parameter.name().text(), Some(parameter.name().span())),
                containing_scope: visible_scope,
                outermost_content: parameter_content_id,
            });
            indexed_generic_parameter_contents.push(DeclContent {
                binding: parameter_binding_id,
                outer_content: None,
                kind: DeclContentKind::GenericParameter(GenericParameterDeclContent {
                    generic_content: generic_content_id
                        .expect("generic parameters require outer generic content"),
                    ordinal,
                    annotation_scope,
                }),
            });
            annotation_scope = visible_scope;
        }

        // Opaque argument binders are deliberately anonymous. Their ordered
        // scopes still make the complete telescope structurally identical to
        // an explicit generic declaration, while the absence of a lookup name
        // prevents source from spelling or constraining the hidden identity.
        for (opaque_ordinal, (parameter_ordinal, anchor)) in
            opaque_parameter_occurrences.iter().copied().enumerate()
        {
            let ordinal = written_generic_parameter_count + opaque_ordinal;
            let parameter_binding_id = generic_parameter_bindings[ordinal];
            let parameter_content_id = generic_parameter_contents[ordinal];
            let visible_scope = self.allocate_scope(Some(annotation_scope));

            indexed_generic_parameter_bindings.push(DeclBinding {
                origin: DeclOrigin::Synthesized(SynthesizedDeclOrigin::new(
                    function_binding_id,
                    SynthesizedDeclRole::ArgumentPositionSomeTypeParameter { parameter_ordinal },
                    Some(anchor),
                )),
                module,
                name: DeclName::Anonymous,
                containing_scope: visible_scope,
                outermost_content: parameter_content_id,
            });
            indexed_generic_parameter_contents.push(DeclContent {
                binding: parameter_binding_id,
                outer_content: None,
                kind: DeclContentKind::GenericParameter(GenericParameterDeclContent {
                    generic_content: generic_content_id
                        .expect("an opaque argument binder requires generic content"),
                    ordinal,
                    annotation_scope,
                }),
            });
            annotation_scope = visible_scope;
        }

        let signature_scope = annotation_scope;

        // Runtime parameters all become visible at body entry, so one scope
        // contains the complete set. Its parent preserves access to the final
        // generic telescope without making runtime parameters visible in one
        // another's signature annotations.
        let body_scope = self.allocate_scope(Some(signature_scope));
        let mut indexed_runtime_parameter_bindings = Vec::with_capacity(runtime_parameter_count);
        let mut indexed_runtime_parameter_contents = Vec::with_capacity(runtime_parameter_count);

        for (ordinal, parameter) in runtime_parameter_syntax.iter().enumerate() {
            let parameter_syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
            let parameter_origin = site.origin(parameter_syntax_id);
            let parameter_binding_id = runtime_parameter_bindings[ordinal];
            let parameter_content_id = runtime_parameter_contents[ordinal];

            self.syntaxes.push(IndexedSyntax {
                origin: SourceSyntaxOrigin {
                    code_block_index,
                    span: parameter.span(),
                },
                kind: IndexedSyntaxKind::FunctionParameter,
            });
            indexed_runtime_parameter_bindings.push(DeclBinding {
                origin: parameter_origin,
                module,
                name: DeclName::named(
                    parameter.internal_name().text(),
                    Some(parameter.internal_name().span()),
                ),
                containing_scope: body_scope,
                outermost_content: parameter_content_id,
            });
            indexed_runtime_parameter_contents.push(DeclContent {
                binding: parameter_binding_id,
                outer_content: None,
                kind: DeclContentKind::FunctionParameter(FunctionParameterDeclContent {
                    function_content: function_content_id,
                    ordinal,
                    opaque_type_parameter: opaque_type_parameter_bindings[ordinal],
                }),
            });
        }

        let exposed_content = generic_content_id.unwrap_or(function_content_id);

        self.bindings.push(DeclBinding {
            origin,
            module,
            name: DeclName::named(function.name().text(), Some(function.name().span())),
            containing_scope: declaration_scope,
            outermost_content: exposed_content,
        });
        self.bindings.extend(indexed_generic_parameter_bindings);
        self.bindings.extend(indexed_runtime_parameter_bindings);

        if let Some(generic_content_id) = generic_content_id {
            self.contents.push(DeclContent {
                binding: function_binding_id,
                outer_content: None,
                kind: DeclContentKind::Generic(GenericDeclContent {
                    parameters: generic_parameter_bindings.clone(),
                    parameter_scope: signature_scope,
                    inner_content: function_content_id,
                }),
            });
            debug_assert_eq!(
                self.contents.len() - 1,
                generic_content_id.index(),
                "generic content should retain its preallocated identity"
            );
        }
        self.contents.extend(indexed_generic_parameter_contents);
        self.contents.push(DeclContent {
            binding: function_binding_id,
            outer_content: generic_content_id,
            kind: DeclContentKind::Function(FunctionDeclContent {
                parameters: runtime_parameter_bindings.clone(),
                body_scope,
            }),
        });
        self.contents.extend(indexed_runtime_parameter_contents);

        // Lookup never observes a binding whose selected content is absent.
        // All mutually-referential records enter their arenas before scope
        // insertion derives names and containing scopes from binding identity.
        self.insert_binding_into_scope(function_binding_id);
        for parameter in &generic_parameter_bindings {
            self.insert_binding_into_scope(*parameter);
        }
        for parameter in &runtime_parameter_bindings {
            self.insert_binding_into_scope(*parameter);
        }

        IndexedFunctionDeclaration {
            binding: function_binding_id,
            exposed_content,
            function_content: function_content_id,
            generic_content: generic_content_id,
            signature_scope,
        }
    }

    /// Indexes a source interface in the program module scope.
    #[allow(
        dead_code,
        reason = "module-scope convenience remains a focused declaration-index test seam"
    )]
    pub(crate) fn index_interface(
        &mut self,
        code_block_index: usize,
        interface: &InterfaceDeclarationSyntax,
    ) -> Result<IndexedInterfaceDeclaration, ReservedInterfaceThisBinding> {
        self.index_interface_in_scope(code_block_index, self.module_scope, interface)
    }

    /// Indexes a source interface directly into an explicit containing scope.
    pub(crate) fn index_interface_in_scope(
        &mut self,
        code_block_index: usize,
        declaration_scope: ScopeID,
        interface: &InterfaceDeclarationSyntax,
    ) -> Result<IndexedInterfaceDeclaration, ReservedInterfaceThisBinding> {
        self.index_interface_in_domain(
            DeclarationSyntaxDomain::Source,
            code_block_index,
            declaration_scope,
            interface,
        )
    }

    /// Indexes an interface from an explicit syntax domain and containing scope.
    pub(crate) fn index_interface_in_domain(
        &mut self,
        domain: DeclarationSyntaxDomain,
        code_block_index: usize,
        declaration_scope: ScopeID,
        interface: &InterfaceDeclarationSyntax,
    ) -> Result<IndexedInterfaceDeclaration, ReservedInterfaceThisBinding> {
        assert!(
            self.scope(declaration_scope).is_some(),
            "an interface requires an indexed same-program containing scope"
        );
        self.index_interface_at_site(
            SyntaxDeclarationSite::new(domain, code_block_index, declaration_scope),
            interface,
        )
    }

    fn index_interface_at_site(
        &mut self,
        site: SyntaxDeclarationSite,
        interface: &InterfaceDeclarationSyntax,
    ) -> Result<IndexedInterfaceDeclaration, ReservedInterfaceThisBinding> {
        let written_parameter_syntax = interface
            .generic_parameters()
            .map(|parameters| parameters.parameters())
            .unwrap_or_default();

        // `This` names the synthesized protocol subject throughout the whole
        // interface. Validate every source binding before extending any arena,
        // so an invalid requirement cannot leave a partially visible interface
        // or protocol constructor input behind.
        if let Some(span) = Self::reserved_interface_this_binding(interface) {
            return Err(ReservedInterfaceThisBinding { span });
        }

        let code_block_index = site.code_block_index();
        let declaration_scope = site.declaration_scope();
        let module = self
            .scope(declaration_scope)
            .expect("an interface syntax site retains its declaration scope")
            .owning_module();
        let interface_syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index,
                span: interface.span(),
            },
            kind: IndexedSyntaxKind::InterfaceDeclaration,
        });

        // An interface is always internally generic. Its complete telescope is
        // `This` followed by every written parameter, even when the source has
        // no angle-bracket clause at all.
        let interface_binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let this_parameter_binding_id = DeclBindingID::new(self.program, self.bindings.len() + 1);
        let written_parameter_binding_start = self.bindings.len() + 2;
        let written_parameter_bindings = (0..written_parameter_syntax.len())
            .map(|ordinal| {
                DeclBindingID::new(self.program, written_parameter_binding_start + ordinal)
            })
            .collect::<Vec<_>>();

        let generic_content_id = DeclContentID::new(self.program, self.contents.len());
        let this_parameter_content_id = DeclContentID::new(self.program, self.contents.len() + 1);
        let written_parameter_content_start = self.contents.len() + 2;
        let written_parameter_contents = (0..written_parameter_syntax.len())
            .map(|ordinal| {
                DeclContentID::new(self.program, written_parameter_content_start + ordinal)
            })
            .collect::<Vec<_>>();
        let protocol_content_id = DeclContentID::new(
            self.program,
            written_parameter_content_start + written_parameter_syntax.len(),
        );

        let this_visible_scope = self.allocate_scope(Some(declaration_scope));
        let mut annotation_scope = this_visible_scope;
        let mut indexed_written_parameter_bindings =
            Vec::with_capacity(written_parameter_syntax.len());
        let mut indexed_written_parameter_contents =
            Vec::with_capacity(written_parameter_syntax.len());

        for (written_ordinal, parameter) in written_parameter_syntax.iter().enumerate() {
            let parameter_syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
            let parameter_binding_id = written_parameter_bindings[written_ordinal];
            let parameter_content_id = written_parameter_contents[written_ordinal];
            let visible_scope = self.allocate_scope(Some(annotation_scope));

            self.syntaxes.push(IndexedSyntax {
                origin: SourceSyntaxOrigin {
                    code_block_index,
                    span: parameter.span(),
                },
                kind: IndexedSyntaxKind::GenericParameter,
            });
            indexed_written_parameter_bindings.push(DeclBinding {
                origin: site.origin(parameter_syntax_id),
                module,
                name: DeclName::named(parameter.name().text(), Some(parameter.name().span())),
                containing_scope: visible_scope,
                outermost_content: parameter_content_id,
            });
            indexed_written_parameter_contents.push(DeclContent {
                binding: parameter_binding_id,
                outer_content: None,
                kind: DeclContentKind::GenericParameter(GenericParameterDeclContent {
                    generic_content: generic_content_id,
                    ordinal: written_ordinal + 1,
                    annotation_scope,
                }),
            });
            annotation_scope = visible_scope;
        }

        let telescope_scope = annotation_scope;
        let requirement_scope = self.allocate_scope(Some(telescope_scope));
        let mut complete_parameter_bindings =
            Vec::with_capacity(written_parameter_bindings.len() + 1);
        complete_parameter_bindings.push(this_parameter_binding_id);
        complete_parameter_bindings.extend(written_parameter_bindings.iter().copied());

        self.bindings.push(DeclBinding {
            origin: site.origin(interface_syntax_id),
            module,
            name: DeclName::named(interface.name().text(), Some(interface.name().span())),
            containing_scope: declaration_scope,
            outermost_content: generic_content_id,
        });
        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Synthesized(SynthesizedDeclOrigin::new(
                interface_binding_id,
                SynthesizedDeclRole::InterfaceThisParameter,
                Some(interface.name().span()),
            )),
            module,
            name: DeclName::named("This", None),
            containing_scope: this_visible_scope,
            outermost_content: this_parameter_content_id,
        });
        self.bindings.extend(indexed_written_parameter_bindings);

        self.contents.push(DeclContent {
            binding: interface_binding_id,
            outer_content: None,
            kind: DeclContentKind::Generic(GenericDeclContent {
                parameters: complete_parameter_bindings,
                parameter_scope: telescope_scope,
                inner_content: protocol_content_id,
            }),
        });
        self.contents.push(DeclContent {
            binding: this_parameter_binding_id,
            outer_content: None,
            kind: DeclContentKind::GenericParameter(GenericParameterDeclContent {
                generic_content: generic_content_id,
                ordinal: 0,
                annotation_scope: declaration_scope,
            }),
        });
        self.contents.extend(indexed_written_parameter_contents);
        self.contents.push(DeclContent {
            binding: interface_binding_id,
            outer_content: Some(generic_content_id),
            kind: DeclContentKind::Protocol(ProtocolDeclContent {
                this_parameter: this_parameter_binding_id,
                requirement_scope,
                requirements: Vec::new(),
            }),
        });

        debug_assert_eq!(
            self.bindings.len() - 1,
            this_parameter_binding_id.index() + written_parameter_bindings.len(),
            "interface bindings should retain their preallocated identities"
        );
        debug_assert_eq!(
            self.contents.len() - 1,
            protocol_content_id.index(),
            "protocol content should retain its preallocated identity"
        );

        self.insert_binding_into_scope(interface_binding_id);
        self.insert_binding_into_scope(this_parameter_binding_id);
        for parameter in &written_parameter_bindings {
            self.insert_binding_into_scope(*parameter);
        }

        let mut requirement_bindings = Vec::with_capacity(interface.body().requirements().len());
        let mut requirement_contents = Vec::with_capacity(interface.body().requirements().len());
        for (ordinal, requirement) in interface.body().requirements().iter().enumerate() {
            let InterfaceRequirementSyntax::Function(requirement) = requirement;
            let indexed = self.index_function_requirement_at_site(
                site,
                requirement_scope,
                protocol_content_id,
                ordinal,
                requirement,
            );
            requirement_bindings.push(indexed.binding());
            requirement_contents.push(indexed.exposed_content());
        }

        let DeclContentKind::Protocol(protocol) =
            &mut self.contents[protocol_content_id.index()].kind
        else {
            unreachable!("protocol content was installed before indexing its requirements");
        };
        protocol.requirements = requirement_bindings.clone();

        Ok(IndexedInterfaceDeclaration {
            binding: interface_binding_id,
            generic_content: generic_content_id,
            protocol_content: protocol_content_id,
            this_parameter: this_parameter_binding_id,
            written_parameters: written_parameter_bindings,
            requirement_bindings,
            requirement_contents,
            telescope_scope,
            requirement_scope,
        })
    }

    fn reserved_interface_this_binding(interface: &InterfaceDeclarationSyntax) -> Option<Span> {
        if let Some(parameter) = interface
            .generic_parameters()
            .into_iter()
            .flat_map(|parameters| parameters.parameters())
            .find(|parameter| parameter.name().text() == "This")
        {
            return Some(parameter.name().span());
        }

        interface
            .body()
            .requirements()
            .iter()
            .find_map(|requirement| {
                let InterfaceRequirementSyntax::Function(requirement) = requirement;
                let signature = requirement.signature();

                if signature.name().text() == "This" {
                    return Some(signature.name().span());
                }
                if let Some(parameter) = signature
                    .generic_parameters()
                    .into_iter()
                    .flat_map(|parameters| parameters.parameters())
                    .find(|parameter| parameter.name().text() == "This")
                {
                    return Some(parameter.name().span());
                }

                signature
                    .parameters()
                    .parameters()
                    .iter()
                    .find(|parameter| parameter.internal_name().text() == "This")
                    .map(|parameter| parameter.internal_name().span())
            })
    }

    fn index_function_requirement_at_site(
        &mut self,
        site: SyntaxDeclarationSite,
        declaration_scope: ScopeID,
        protocol_content: DeclContentID,
        requirement_ordinal: usize,
        requirement: &FunctionRequirementSyntax,
    ) -> IndexedFunctionRequirementDeclaration {
        let code_block_index = site.code_block_index();
        let module = self
            .scope(declaration_scope)
            .expect("a requirement syntax site retains its declaration scope")
            .owning_module();
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index,
                span: requirement.span(),
            },
            kind: IndexedSyntaxKind::FunctionRequirement,
        });

        let signature = requirement.signature();
        let generic_parameter_syntax = signature
            .generic_parameters()
            .map(|parameters| parameters.parameters())
            .unwrap_or_default();
        let requirement_parameter_syntax = signature.parameters().parameters();
        let generic_layer_count = usize::from(signature.generic_parameters().is_some());
        let generic_parameter_count = generic_parameter_syntax.len();
        let requirement_parameter_count = requirement_parameter_syntax.len();

        let requirement_binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let generic_binding_start = self.bindings.len() + 1;
        let requirement_binding_start = generic_binding_start + generic_parameter_count;
        let generic_parameter_bindings = (0..generic_parameter_count)
            .map(|ordinal| DeclBindingID::new(self.program, generic_binding_start + ordinal))
            .collect::<Vec<_>>();
        let requirement_parameter_bindings = (0..requirement_parameter_count)
            .map(|ordinal| DeclBindingID::new(self.program, requirement_binding_start + ordinal))
            .collect::<Vec<_>>();

        let generic_content_id = signature
            .generic_parameters()
            .map(|_| DeclContentID::new(self.program, self.contents.len()));
        let generic_parameter_content_start = self.contents.len() + generic_layer_count;
        let generic_parameter_contents = (0..generic_parameter_count)
            .map(|ordinal| {
                DeclContentID::new(self.program, generic_parameter_content_start + ordinal)
            })
            .collect::<Vec<_>>();
        let requirement_content_id = DeclContentID::new(
            self.program,
            generic_parameter_content_start + generic_parameter_count,
        );
        let requirement_parameter_content_start = requirement_content_id.index() + 1;
        let requirement_parameter_contents = (0..requirement_parameter_count)
            .map(|ordinal| {
                DeclContentID::new(self.program, requirement_parameter_content_start + ordinal)
            })
            .collect::<Vec<_>>();

        let mut annotation_scope = declaration_scope;
        let mut indexed_generic_parameter_bindings = Vec::with_capacity(generic_parameter_count);
        let mut indexed_generic_parameter_contents = Vec::with_capacity(generic_parameter_count);
        for (ordinal, parameter) in generic_parameter_syntax.iter().enumerate() {
            let parameter_syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
            let visible_scope = self.allocate_scope(Some(annotation_scope));
            self.syntaxes.push(IndexedSyntax {
                origin: SourceSyntaxOrigin {
                    code_block_index,
                    span: parameter.span(),
                },
                kind: IndexedSyntaxKind::GenericParameter,
            });
            indexed_generic_parameter_bindings.push(DeclBinding {
                origin: site.origin(parameter_syntax_id),
                module,
                name: DeclName::named(parameter.name().text(), Some(parameter.name().span())),
                containing_scope: visible_scope,
                outermost_content: generic_parameter_contents[ordinal],
            });
            indexed_generic_parameter_contents.push(DeclContent {
                binding: generic_parameter_bindings[ordinal],
                outer_content: None,
                kind: DeclContentKind::GenericParameter(GenericParameterDeclContent {
                    generic_content: generic_content_id
                        .expect("generic requirement parameters require generic content"),
                    ordinal,
                    annotation_scope,
                }),
            });
            annotation_scope = visible_scope;
        }
        let signature_scope = annotation_scope;
        let parameter_scope = self.allocate_scope(Some(signature_scope));

        let mut indexed_requirement_parameter_bindings =
            Vec::with_capacity(requirement_parameter_count);
        let mut indexed_requirement_parameter_contents =
            Vec::with_capacity(requirement_parameter_count);
        for (ordinal, parameter) in requirement_parameter_syntax.iter().enumerate() {
            let parameter_syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
            self.syntaxes.push(IndexedSyntax {
                origin: SourceSyntaxOrigin {
                    code_block_index,
                    span: parameter.span(),
                },
                kind: IndexedSyntaxKind::FunctionRequirementParameter,
            });
            indexed_requirement_parameter_bindings.push(DeclBinding {
                origin: site.origin(parameter_syntax_id),
                module,
                name: DeclName::named(
                    parameter.internal_name().text(),
                    Some(parameter.internal_name().span()),
                ),
                containing_scope: parameter_scope,
                outermost_content: requirement_parameter_contents[ordinal],
            });
            indexed_requirement_parameter_contents.push(DeclContent {
                binding: requirement_parameter_bindings[ordinal],
                outer_content: None,
                kind: DeclContentKind::FunctionRequirementParameter(
                    FunctionRequirementParameterDeclContent {
                        requirement_content: requirement_content_id,
                        ordinal,
                    },
                ),
            });
        }

        let exposed_content = generic_content_id.unwrap_or(requirement_content_id);
        self.bindings.push(DeclBinding {
            origin: site.origin(syntax_id),
            module,
            name: DeclName::named(signature.name().text(), Some(signature.name().span())),
            containing_scope: declaration_scope,
            outermost_content: exposed_content,
        });
        self.bindings.extend(indexed_generic_parameter_bindings);
        self.bindings.extend(indexed_requirement_parameter_bindings);

        if let Some(generic_content_id) = generic_content_id {
            self.contents.push(DeclContent {
                binding: requirement_binding_id,
                outer_content: None,
                kind: DeclContentKind::Generic(GenericDeclContent {
                    parameters: generic_parameter_bindings.clone(),
                    parameter_scope: signature_scope,
                    inner_content: requirement_content_id,
                }),
            });
            debug_assert_eq!(
                self.contents.len() - 1,
                generic_content_id.index(),
                "generic requirement content should retain its preallocated identity"
            );
        }
        self.contents.extend(indexed_generic_parameter_contents);
        self.contents.push(DeclContent {
            binding: requirement_binding_id,
            outer_content: generic_content_id,
            kind: DeclContentKind::FunctionRequirement(FunctionRequirementDeclContent {
                protocol_content,
                ordinal: requirement_ordinal,
                parameters: requirement_parameter_bindings.clone(),
                parameter_scope,
            }),
        });
        self.contents.extend(indexed_requirement_parameter_contents);

        self.insert_binding_into_scope(requirement_binding_id);
        for parameter in &generic_parameter_bindings {
            self.insert_binding_into_scope(*parameter);
        }
        for parameter in &requirement_parameter_bindings {
            self.insert_binding_into_scope(*parameter);
        }

        IndexedFunctionRequirementDeclaration {
            binding: requirement_binding_id,
            exposed_content,
            requirement_content: requirement_content_id,
            generic_content: generic_content_id,
            signature_scope,
        }
    }

    /// Indexes an anonymous source implementation in the module scope.
    #[allow(
        dead_code,
        reason = "module-scope convenience remains a focused declaration-index test seam"
    )]
    pub(crate) fn index_implementation(
        &mut self,
        code_block_index: usize,
        implementation: &ImplementationDeclarationSyntax,
    ) -> IndexedImplementationDeclaration {
        self.index_implementation_in_scope(code_block_index, self.module_scope, implementation)
    }

    /// Indexes an implementation shell into an explicit containing scope.
    ///
    /// This operation records the anonymous binding, optional generic
    /// telescope, body scope, and conformance inventory. Body declarations are
    /// subsequently indexed into the returned member scope and recorded with
    /// [`Self::record_implementation_member`].
    pub(crate) fn index_implementation_in_scope(
        &mut self,
        code_block_index: usize,
        declaration_scope: ScopeID,
        implementation: &ImplementationDeclarationSyntax,
    ) -> IndexedImplementationDeclaration {
        self.index_implementation_in_domain(
            DeclarationSyntaxDomain::Source,
            code_block_index,
            declaration_scope,
            implementation,
        )
    }

    /// Indexes an implementation from an explicit syntax domain and containing scope.
    pub(crate) fn index_implementation_in_domain(
        &mut self,
        domain: DeclarationSyntaxDomain,
        code_block_index: usize,
        declaration_scope: ScopeID,
        implementation: &ImplementationDeclarationSyntax,
    ) -> IndexedImplementationDeclaration {
        assert!(
            self.scope(declaration_scope).is_some(),
            "an implementation requires an indexed same-program containing scope"
        );
        self.index_implementation_at_site(
            SyntaxDeclarationSite::new(domain, code_block_index, declaration_scope),
            implementation,
        )
    }

    fn index_implementation_at_site(
        &mut self,
        site: SyntaxDeclarationSite,
        implementation: &ImplementationDeclarationSyntax,
    ) -> IndexedImplementationDeclaration {
        let code_block_index = site.code_block_index();
        let declaration_scope = site.declaration_scope();
        let module = self
            .scope(declaration_scope)
            .expect("an implementation syntax site retains its declaration scope")
            .owning_module();
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index,
                span: implementation.span(),
            },
            kind: IndexedSyntaxKind::ImplementationDeclaration,
        });

        let generic_parameter_syntax = implementation
            .generic_parameters()
            .map(|parameters| parameters.parameters())
            .unwrap_or_default();
        let generic_layer_count = usize::from(implementation.generic_parameters().is_some());
        let implementation_binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let generic_binding_start = self.bindings.len() + 1;
        let generic_parameter_bindings = (0..generic_parameter_syntax.len())
            .map(|ordinal| DeclBindingID::new(self.program, generic_binding_start + ordinal))
            .collect::<Vec<_>>();
        let generic_content_id = implementation
            .generic_parameters()
            .map(|_| DeclContentID::new(self.program, self.contents.len()));
        let generic_parameter_content_start = self.contents.len() + generic_layer_count;
        let generic_parameter_contents = (0..generic_parameter_syntax.len())
            .map(|ordinal| {
                DeclContentID::new(self.program, generic_parameter_content_start + ordinal)
            })
            .collect::<Vec<_>>();
        let implementation_content_id = DeclContentID::new(
            self.program,
            generic_parameter_content_start + generic_parameter_syntax.len(),
        );

        let mut annotation_scope = declaration_scope;
        let mut indexed_generic_parameter_bindings =
            Vec::with_capacity(generic_parameter_syntax.len());
        let mut indexed_generic_parameter_contents =
            Vec::with_capacity(generic_parameter_syntax.len());
        for (ordinal, parameter) in generic_parameter_syntax.iter().enumerate() {
            let parameter_syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
            let visible_scope = self.allocate_scope(Some(annotation_scope));
            self.syntaxes.push(IndexedSyntax {
                origin: SourceSyntaxOrigin {
                    code_block_index,
                    span: parameter.span(),
                },
                kind: IndexedSyntaxKind::GenericParameter,
            });
            indexed_generic_parameter_bindings.push(DeclBinding {
                origin: site.origin(parameter_syntax_id),
                module,
                name: DeclName::named(parameter.name().text(), Some(parameter.name().span())),
                containing_scope: visible_scope,
                outermost_content: generic_parameter_contents[ordinal],
            });
            indexed_generic_parameter_contents.push(DeclContent {
                binding: generic_parameter_bindings[ordinal],
                outer_content: None,
                kind: DeclContentKind::GenericParameter(GenericParameterDeclContent {
                    generic_content: generic_content_id
                        .expect("generic implementation parameters require generic content"),
                    ordinal,
                    annotation_scope,
                }),
            });
            annotation_scope = visible_scope;
        }

        let telescope_scope = annotation_scope;
        let member_scope = self.allocate_scope(Some(telescope_scope));
        let exposed_content = generic_content_id.unwrap_or(implementation_content_id);
        let implementation_kind = if implementation.conformance().is_some() {
            ImplementationKind::Conformance
        } else {
            ImplementationKind::Plain
        };

        self.bindings.push(DeclBinding {
            origin: site.origin(syntax_id),
            module,
            name: DeclName::Anonymous,
            containing_scope: declaration_scope,
            outermost_content: exposed_content,
        });
        self.bindings.extend(indexed_generic_parameter_bindings);
        if let Some(generic_content_id) = generic_content_id {
            self.contents.push(DeclContent {
                binding: implementation_binding_id,
                outer_content: None,
                kind: DeclContentKind::Generic(GenericDeclContent {
                    parameters: generic_parameter_bindings.clone(),
                    parameter_scope: telescope_scope,
                    inner_content: implementation_content_id,
                }),
            });
            debug_assert_eq!(
                self.contents.len() - 1,
                generic_content_id.index(),
                "generic implementation content should retain its preallocated identity"
            );
        }
        self.contents.extend(indexed_generic_parameter_contents);
        self.contents.push(DeclContent {
            binding: implementation_binding_id,
            outer_content: generic_content_id,
            kind: DeclContentKind::Implementation(ImplementationDeclContent {
                kind: implementation_kind,
                telescope_scope,
                member_scope,
                direct_members: Vec::new(),
            }),
        });

        self.insert_binding_into_scope(implementation_binding_id);
        for parameter in &generic_parameter_bindings {
            self.insert_binding_into_scope(*parameter);
        }
        self.implementation_bindings.push(implementation_binding_id);
        if implementation_kind == ImplementationKind::Conformance {
            self.conformance_implementation_bindings
                .entry(declaration_scope)
                .or_default()
                .push(implementation_binding_id);
        }

        IndexedImplementationDeclaration {
            binding: implementation_binding_id,
            exposed_content,
            implementation_content: implementation_content_id,
            generic_content: generic_content_id,
            telescope_scope,
            member_scope,
        }
    }

    /// Records one named declaration as a direct implementation-body member.
    ///
    /// Lexical insertion happens when the member itself is indexed. This
    /// operation records direct ownership and rejects anonymous nested
    /// implementations as members. The list retains source order for stable
    /// diagnostics and dumps; later matching treats membership as unordered.
    pub(crate) fn record_implementation_member(
        &mut self,
        implementation_content: DeclContentID,
        member: DeclBindingID,
    ) -> Result<(), ImplementationMemberError> {
        let member_data = self
            .binding(member)
            .ok_or(ImplementationMemberError::UnknownMember { member })?;
        if matches!(member_data.name(), DeclName::Anonymous) {
            return Err(ImplementationMemberError::AnonymousMember { member });
        }
        let actual_scope = member_data.containing_scope();

        let content = self.content(implementation_content).ok_or(
            ImplementationMemberError::UnknownImplementation {
                implementation_content,
            },
        )?;
        let DeclContentKind::Implementation(implementation) = content.kind() else {
            return Err(ImplementationMemberError::UnknownImplementation {
                implementation_content,
            });
        };
        let expected_scope = implementation.member_scope();
        if actual_scope != expected_scope {
            return Err(
                ImplementationMemberError::MemberOutsideImplementationScope {
                    member,
                    expected_scope,
                    actual_scope,
                },
            );
        }
        if implementation.direct_members().contains(&member) {
            return Err(ImplementationMemberError::DuplicateMember { member });
        }

        let DeclContentKind::Implementation(implementation) =
            &mut self.contents[implementation_content.index()].kind
        else {
            unreachable!("implementation content was validated before mutation");
        };
        implementation.direct_members.push(member);
        Ok(())
    }

    #[allow(
        dead_code,
        reason = "module-scope convenience remains a focused declaration-index test seam"
    )]
    pub(crate) fn index_alias(
        &mut self,
        code_block_index: usize,
        alias: &AliasDeclarationSyntax,
    ) -> (SyntaxID, DeclBindingID, DeclContentID) {
        self.index_alias_in_scope(code_block_index, self.module_scope, alias)
    }

    /// Indexes a source alias directly into an explicit containing scope.
    pub(crate) fn index_alias_in_scope(
        &mut self,
        code_block_index: usize,
        declaration_scope: ScopeID,
        alias: &AliasDeclarationSyntax,
    ) -> (SyntaxID, DeclBindingID, DeclContentID) {
        self.index_alias_in_domain(
            DeclarationSyntaxDomain::Source,
            code_block_index,
            declaration_scope,
            alias,
        )
    }

    /// Indexes an alias from an explicit syntax domain and containing scope.
    pub(crate) fn index_alias_in_domain(
        &mut self,
        domain: DeclarationSyntaxDomain,
        code_block_index: usize,
        declaration_scope: ScopeID,
        alias: &AliasDeclarationSyntax,
    ) -> (SyntaxID, DeclBindingID, DeclContentID) {
        assert!(
            self.scope(declaration_scope).is_some(),
            "an alias requires an indexed same-program containing scope"
        );
        self.index_alias_at_site(
            SyntaxDeclarationSite::new(domain, code_block_index, declaration_scope),
            alias,
        )
    }

    fn index_alias_at_site(
        &mut self,
        site: SyntaxDeclarationSite,
        alias: &AliasDeclarationSyntax,
    ) -> (SyntaxID, DeclBindingID, DeclContentID) {
        let code_block_index = site.code_block_index();
        let declaration_scope = site.declaration_scope();
        let module = self
            .scope(declaration_scope)
            .expect("an alias syntax site retains its declaration scope")
            .owning_module();
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index,
                span: alias.span(),
            },
            kind: IndexedSyntaxKind::AliasDeclaration,
        });

        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        let origin = site.origin(syntax_id);

        self.bindings.push(DeclBinding {
            origin,
            module,
            name: DeclName::named(alias.name().text(), Some(alias.name().span())),
            containing_scope: declaration_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::Alias(AliasDeclContent),
        });
        self.insert_binding_into_scope(binding_id);

        (syntax_id, binding_id, content_id)
    }

    pub(crate) fn reference_to_content(&self, content: DeclContentID) -> DeclRef {
        DeclRef::new(content, self.empty_substitutions)
    }

    fn reference_to_binding(&self, binding: DeclBindingID) -> DeclRef {
        let content = self.bindings[binding.index()].outermost_content;
        self.reference_to_content(content)
    }

    fn allocate_scope(&mut self, parent: Option<ScopeID>) -> ScopeID {
        let parent_scope = parent
            .and_then(|scope| self.scope(scope))
            .expect("ordinary lexical scopes require a known parent");
        self.allocate_scope_with_owner(
            parent_scope.owning_module,
            parent,
            parent_scope.kernel_intrinsics_visible,
        )
    }

    fn allocate_module_root_scope(
        &mut self,
        owning_module: ModuleID,
        parent: Option<ScopeID>,
        kernel_intrinsics_visible: bool,
    ) -> ScopeID {
        assert!(
            owning_module.belongs_to(self.program),
            "a module root scope requires a same-program owner",
        );
        let scope =
            self.allocate_scope_with_owner(owning_module, parent, kernel_intrinsics_visible);
        let previous = self.module_scopes.insert(owning_module, scope);
        assert!(previous.is_none(), "one module owns exactly one root scope");
        scope
    }

    fn allocate_scope_with_owner(
        &mut self,
        owning_module: ModuleID,
        parent: Option<ScopeID>,
        kernel_intrinsics_visible: bool,
    ) -> ScopeID {
        let id = ScopeID::new(self.program, self.scopes.len());
        self.scopes.push(Scope {
            owning_module,
            parent,
            kernel_intrinsics_visible,
            names: HashMap::new(),
        });
        id
    }

    /// Binds one previously validated primitive claim to its canonical type.
    pub(crate) fn bind_kernel_primitive_type(
        &mut self,
        claim: ValidatedKernelPrimitiveTypeClaim<'_>,
        types: &TypeStore,
    ) -> BoundKernelPrimitiveDeclaration {
        assert!(
            types.belongs_to_program(self.program),
            "kernel primitive binding requires a same-program type store"
        );
        let role = claim.role();
        let declaration = claim.declaration();
        let type_declaration = claim.type_declaration();
        let checked_type = role.checked_type(types);
        assert_eq!(
            type_declaration.name().text(),
            role.declaration_name(),
            "kernel primitive binding requires a validated declaration name"
        );
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                // The trusted kernel is one complete plain-source component,
                // not one chunk in a literate document. Its only module syntax
                // therefore has the component-local coordinate zero.
                code_block_index: 0,
                span: declaration.span(),
            },
            kind: IndexedSyntaxKind::KernelPrimitiveTypeDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());

        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Kernel(syntax_id),
            module: self
                .scope(self.kernel_scope)
                .expect("the kernel binding scope resolves")
                .owning_module(),
            name: DeclName::named(
                type_declaration.name().text(),
                Some(type_declaration.name().span()),
            ),
            containing_scope: self.kernel_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::BuiltinType(BuiltinTypeDeclContent { role, checked_type }),
        });
        self.insert_binding_into_scope(binding_id);
        BoundKernelPrimitiveDeclaration::new(
            self.program,
            role,
            self.reference_to_content(content_id),
        )
    }

    /// Binds one authenticated structural family without inventing a type term.
    ///
    /// The resulting declaration participates in ordinary lexical lookup, but
    /// only the sealed role-bearing return value can enter the checked-kernel
    /// registry. Later tuple elaboration can therefore compare declaration
    /// identity without granting privilege to another binding named `Tuple`.
    pub(crate) fn bind_kernel_structural_type(
        &mut self,
        claim: ValidatedKernelStructuralTypeClaim<'_>,
    ) -> BoundKernelStructuralTypeDeclaration {
        let role = claim.role();
        let declaration = claim.declaration();
        let type_declaration = claim.type_declaration();
        assert_eq!(
            type_declaration.name().text(),
            role.declaration_name(),
            "kernel structural binding requires a validated declaration name"
        );
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: 0,
                span: declaration.span(),
            },
            kind: IndexedSyntaxKind::KernelStructuralTypeDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());

        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Kernel(syntax_id),
            module: self
                .scope(self.kernel_scope)
                .expect("the kernel binding scope resolves")
                .owning_module(),
            name: DeclName::named(
                type_declaration.name().text(),
                Some(type_declaration.name().span()),
            ),
            containing_scope: self.kernel_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::KernelStructuralType(KernelStructuralTypeDeclContent { role }),
        });
        self.insert_binding_into_scope(binding_id);
        BoundKernelStructuralTypeDeclaration::new(
            self.program,
            role,
            self.reference_to_content(content_id),
        )
    }

    /// Binds one already-authenticated target-carrier claim into its exact module.
    ///
    /// Authentication is deliberately complete before this mutating operation
    /// runs. Binding therefore cannot expose a partial C or POSIX inventory even
    /// transiently through a successful checked program.
    pub(crate) fn bind_target_carrier(
        &mut self,
        claim: ValidatedTargetCarrierClaim<'_>,
        checked_type: CheckedTypeTerm,
    ) -> DeclRef {
        let carrier = claim.carrier();
        let module = claim.module();
        let declaration = claim.declaration();
        let type_declaration = claim.type_declaration();
        assert_eq!(
            type_declaration.name().text(),
            carrier.declaration_name(),
            "target-carrier binding requires a validated declaration name",
        );
        let containing_scope = self
            .module_scope_for(module)
            .expect("an authenticated carrier module retains its root scope");
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: claim.code_block_index(),
                span: declaration.span(),
            },
            kind: IndexedSyntaxKind::TargetCarrierDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());

        self.bindings.push(DeclBinding {
            origin: DeclOrigin::TargetFacility(syntax_id),
            module,
            name: DeclName::named(
                type_declaration.name().text(),
                Some(type_declaration.name().span()),
            ),
            containing_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::TargetCarrier(TargetCarrierDeclContent {
                carrier,
                checked_type,
            }),
        });
        self.insert_binding_into_scope(binding_id);
        self.reference_to_content(content_id)
    }

    /// Binds one authenticated non-first-class region capability type.
    pub(crate) fn bind_foreign_byte_region_type(
        &mut self,
        claim: ValidatedForeignByteRegionTypeClaim<'_>,
        checked_type: CheckedTypeTerm,
    ) -> ForeignByteRegionTypeID {
        let module = claim.module();
        let syntax = claim.declaration();
        let type_declaration = claim.type_declaration();
        let containing_scope = self
            .module_scope_for(module)
            .expect("the authenticated C module retains its root scope");
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: claim.code_block_index(),
                span: syntax.span(),
            },
            kind: IndexedSyntaxKind::ForeignByteRegionTypeDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        let declaration = self.reference_to_content(content_id);
        let region_type = claim.type_id(declaration);
        self.bindings.push(DeclBinding {
            origin: DeclOrigin::TargetFacility(syntax_id),
            module,
            name: DeclName::named(
                type_declaration.name().text(),
                Some(type_declaration.name().span()),
            ),
            containing_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::ForeignByteRegionType(ForeignByteRegionTypeDeclContent {
                region_type,
                checked_type,
            }),
        });
        self.insert_binding_into_scope(binding_id);
        region_type
    }

    /// Binds the fully authenticated Core array family in its component scope.
    ///
    /// The declaration content stores only the closed structural role. The
    /// exact self-reference cannot exist until this append-only insertion has
    /// allocated content identity, so the returned constructor identity is
    /// retained by [`crate::CheckedCoreRegistry`] after binding.
    pub(crate) fn bind_core_array_constructor(
        &mut self,
        claim: AuthenticatedCoreArrayClaim<'_>,
    ) -> CoreArrayConstructorID {
        let module = claim.module();
        let syntax = claim.declaration();
        let type_claim = syntax.type_claim();
        let containing_scope = self
            .module_scope_for(module)
            .expect("an authenticated Core module retains its root scope");
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: claim.code_block_index(),
                span: syntax.span(),
            },
            kind: IndexedSyntaxKind::CoreTypeDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Core(syntax_id),
            module,
            name: DeclName::named(type_claim.name().text(), Some(type_claim.name().span())),
            containing_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::CoreStructuralType(CoreStructuralTypeDeclContent {
                structural_type: CoreStructuralType::Array,
            }),
        });
        self.insert_binding_into_scope(binding_id);
        CoreArrayConstructorID::new(self.reference_to_content(content_id))
    }

    /// Binds authenticated `Core.Byte` as one ordinary scalar type value.
    ///
    /// The canonical checked term is minted only after the Core claim has
    /// crossed its provenance-and-shape gate. Qualified lookup and later bare
    /// projection reuse this exact binding rather than constructing aliases.
    pub(crate) fn bind_core_byte_type(
        &mut self,
        claim: AuthenticatedCoreByteClaim<'_>,
        checked_type: CheckedTypeTerm,
    ) -> DeclRef {
        let module = claim.module();
        let syntax = claim.declaration();
        let type_claim = syntax.type_claim();
        let containing_scope = self
            .module_scope_for(module)
            .expect("an authenticated Core module retains its root scope");
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: claim.code_block_index(),
                span: syntax.span(),
            },
            kind: IndexedSyntaxKind::CoreTypeDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Core(syntax_id),
            module,
            name: DeclName::named(type_claim.name().text(), Some(type_claim.name().span())),
            containing_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::CoreScalarType(CoreScalarTypeDeclContent {
                scalar_type: CoreScalarType::Byte,
                checked_type,
            }),
        });
        self.insert_binding_into_scope(binding_id);
        self.reference_to_content(content_id)
    }

    /// Binds authenticated `Core.String` as one permanent ordinary value type.
    ///
    /// Qualified lookup and automatic bare projection share this exact binding.
    /// The declaration grants no backing-storage or C-string privilege; only
    /// separately authenticated String operations can observe its UTF-8 data.
    pub(crate) fn bind_core_string_type(
        &mut self,
        claim: AuthenticatedCoreStringClaim<'_>,
        checked_type: CheckedTypeTerm,
    ) -> DeclRef {
        let module = claim.module();
        let syntax = claim.declaration();
        let type_claim = syntax.type_claim();
        let containing_scope = self
            .module_scope_for(module)
            .expect("an authenticated Core module retains its root scope");
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: claim.code_block_index(),
                span: syntax.span(),
            },
            kind: IndexedSyntaxKind::CoreTypeDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Core(syntax_id),
            module,
            name: DeclName::named(type_claim.name().text(), Some(type_claim.name().span())),
            containing_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::CoreStringType(CoreStringTypeDeclContent { checked_type }),
        });
        self.insert_binding_into_scope(binding_id);
        self.reference_to_content(content_id)
    }

    /// Projects one exact existing binding into another same-program scope.
    ///
    /// This operation deliberately creates no alias and changes no declaration
    /// ownership. It is reserved for the one language-specified automatic
    /// compiler-authorized bare Core projections; callers must diagnose
    /// collisions before entry.
    pub(crate) fn project_existing_binding(
        &mut self,
        binding: DeclBindingID,
        destination: ScopeID,
    ) {
        assert!(
            binding.belongs_to(self.program) && destination.belongs_to(self.program),
            "a projected binding and destination must share one semantic program",
        );
        let name = self
            .binding(binding)
            .and_then(|binding| binding.name().text())
            .expect("only a named existing binding may be projected")
            .to_owned();
        let bucket = self.scopes[destination.index()]
            .names
            .entry(name)
            .or_default();
        assert!(
            !bucket.contains(&binding),
            "one exact binding may enter a destination scope once",
        );
        bucket.push(binding);
    }

    /// Binds one fully authenticated `C.Ptr` claim into its exact module.
    ///
    /// The claim carries both structural validation and the exact kernel-`Type`
    /// classifier proof. It is the capability that seals the newly allocated
    /// declaration reference as a target-pointer constructor; no structural
    /// claim or general `DeclRef` can manufacture that identity.
    pub(crate) fn bind_target_pointer_constructor(
        &mut self,
        claim: AuthenticatedTargetPointerConstructorClaim<'_>,
    ) -> TargetPointerConstructorID {
        let module = claim.module();
        let declaration = claim.declaration();
        let type_declaration = claim.type_declaration();
        let containing_scope = self
            .module_scope_for(module)
            .expect("an authenticated pointer module retains its root scope");
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: claim.code_block_index(),
                span: declaration.span(),
            },
            kind: IndexedSyntaxKind::TargetPointerConstructorDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        let declaration = self.reference_to_content(content_id);
        let constructor = claim.constructor_id(declaration);

        self.bindings.push(DeclBinding {
            origin: DeclOrigin::TargetFacility(syntax_id),
            module,
            name: DeclName::named(
                type_declaration.name().text(),
                Some(type_declaration.name().span()),
            ),
            containing_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::TargetPointerConstructor(TargetPointerConstructorDeclContent {
                constructor,
            }),
        });
        self.insert_binding_into_scope(binding_id);
        constructor
    }

    /// Binds one fully authenticated target operation into ordinary lookup.
    ///
    /// The consumed claim couples structural provenance, canonical signature,
    /// and compiler operation identity. Consequently no general declaration
    /// binder can manufacture target-operation lowering authority.
    pub(crate) fn bind_target_operation(
        &mut self,
        claim: AuthenticatedTargetOperationClaim<'_>,
    ) -> CompilerOperationID {
        assert!(
            claim.belongs_to_program(self.program),
            "target-operation binding requires same-program authenticated evidence",
        );
        let module = claim.module();
        let declaration_syntax = claim.declaration();
        let function = claim.function_declaration();
        let containing_scope = self
            .module_scope_for(module)
            .expect("an authenticated target-operation module retains its root scope");
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: claim.code_block_index(),
                span: declaration_syntax.span(),
            },
            kind: IndexedSyntaxKind::CompilerOperationDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        let declaration = self.reference_to_content(content_id);
        let operation = claim.operation_id(declaration);

        self.bindings.push(DeclBinding {
            origin: DeclOrigin::TargetFacility(syntax_id),
            module,
            name: DeclName::named(
                function.signature().name().text(),
                Some(function.signature().name().span()),
            ),
            containing_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::CompilerOperation(CompilerOperationDeclContent {
                operation,
                signature: claim.checked_signature().clone(),
            }),
        });
        self.insert_binding_into_scope(binding_id);
        operation
    }

    /// Binds one authenticated target scalar boundary through shared callable content.
    pub(crate) fn bind_target_scalar_boundary_operation(
        &mut self,
        claim: AuthenticatedTargetScalarBoundaryClaim<'_>,
    ) -> ScalarBoundaryOperationID {
        let module = claim.module();
        let declaration_syntax = claim.declaration();
        let function = claim.function_declaration();
        let containing_scope = self
            .module_scope_for(module)
            .expect("an authenticated target scalar module retains its root scope");
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: claim.code_block_index(),
                span: declaration_syntax.span(),
            },
            kind: IndexedSyntaxKind::CompilerOperationDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        let declaration = self.reference_to_content(content_id);
        let operation = claim.operation_id(declaration);
        self.bindings.push(DeclBinding {
            origin: DeclOrigin::TargetFacility(syntax_id),
            module,
            name: DeclName::named(
                function.signature().name().text(),
                Some(function.signature().name().span()),
            ),
            containing_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::CompilerOperation(CompilerOperationDeclContent {
                operation: operation.compiler_operation(),
                signature: claim.signature().clone(),
            }),
        });
        self.insert_binding_into_scope(binding_id);
        operation
    }

    /// Binds one authenticated Core scalar-boundary operation into ordinary lookup.
    ///
    /// This seam consumes the capability produced by Core provenance and
    /// canonical-signature authentication. The resulting declaration behaves
    /// like an ordinary direct callable, while its sealed content remains the
    /// only path by which lowering can obtain scalar-boundary authority.
    pub(crate) fn bind_core_scalar_boundary_operation(
        &mut self,
        claim: AuthenticatedCoreOperationClaim<'_>,
    ) -> ScalarBoundaryOperationID {
        let module = claim.module();
        let declaration_syntax = claim.declaration();
        let containing_scope = self
            .module_scope_for(module)
            .expect("an authenticated Core operation retains its module scope");
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: claim.code_block_index(),
                span: declaration_syntax.span(),
            },
            kind: IndexedSyntaxKind::CoreOperationDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        let declaration = self.reference_to_content(content_id);
        let operation = claim.operation_id(declaration);

        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Core(syntax_id),
            module,
            name: DeclName::named(
                declaration_syntax.signature().name().text(),
                Some(declaration_syntax.signature().name().span()),
            ),
            containing_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::CompilerOperation(CompilerOperationDeclContent {
                operation: operation.compiler_operation(),
                signature: claim.signature().clone(),
            }),
        });
        self.insert_binding_into_scope(binding_id);
        operation
    }

    /// Binds one authenticated Core String observation into ordinary lookup.
    ///
    /// The family-specific claim carries the exact operation case and the
    /// reusable authenticated Core-function signature. Shared compiler-
    /// operation content then gives calls stable lowering authority without
    /// reclassifying the declaration as a source function.
    pub(crate) fn bind_core_string_operation(
        &mut self,
        claim: AuthenticatedCoreStringOperationClaim<'_>,
    ) -> StringOperationID {
        let module = claim.module();
        let declaration_syntax = claim.declaration();
        let containing_scope = self
            .module_scope_for(module)
            .expect("an authenticated Core String operation retains its module scope");
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: claim.code_block_index(),
                span: declaration_syntax.span(),
            },
            kind: IndexedSyntaxKind::CoreOperationDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        let declaration = self.reference_to_content(content_id);
        let operation = claim.operation_id(declaration);

        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Core(syntax_id),
            module,
            name: DeclName::named(
                declaration_syntax.signature().name().text(),
                Some(declaration_syntax.signature().name().span()),
            ),
            containing_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::CompilerOperation(CompilerOperationDeclContent {
                operation: operation.compiler_operation(),
                signature: claim.signature().clone(),
            }),
        });
        self.insert_binding_into_scope(binding_id);
        operation
    }

    /// Binds one authenticated region constructor as a deliberately non-callable name.
    ///
    /// The binding participates in qualified source lookup only so the
    /// foreign-argument checker can prove provenance. It carries no callable
    /// signature and cannot enter ordinary overload selection or value use.
    pub(crate) fn bind_foreign_byte_region_operation(
        &mut self,
        claim: AuthenticatedForeignByteRegionOperationClaim<'_>,
    ) -> ForeignByteRegionOperationID {
        let module = claim.module();
        let declaration_syntax = claim.declaration();
        let function = claim.function_declaration();
        let containing_scope = self
            .module_scope_for(module)
            .expect("the authenticated C module retains its root scope");
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: claim.code_block_index(),
                span: declaration_syntax.span(),
            },
            kind: IndexedSyntaxKind::ForeignByteRegionOperationDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        let declaration = self.reference_to_content(content_id);
        let operation = claim.operation_id(declaration);
        self.bindings.push(DeclBinding {
            origin: DeclOrigin::TargetFacility(syntax_id),
            module,
            name: DeclName::named(
                function.signature().name().text(),
                Some(function.signature().name().span()),
            ),
            containing_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::ForeignByteRegionOperation(
                ForeignByteRegionOperationDeclContent { operation },
            ),
        });
        self.insert_binding_into_scope(binding_id);
        operation
    }

    /// Binds one member of a fully checked foreign-declaration batch.
    ///
    /// The caller allocates `foreign_function` from the same program-owned
    /// store and invokes this operation only after every foreign declaration
    /// has passed surface, linkage, logical-signature, and ABI validation. This
    /// mutating seam therefore cannot turn a merely parsed linkage claim into
    /// declaration authority.
    pub(crate) fn bind_foreign_function(
        &mut self,
        foreign_function: ForeignFunctionID,
        draft: &ValidatedForeignFunctionDraft,
    ) -> DeclRef {
        assert!(
            foreign_function.belongs_to_program(self.program),
            "foreign declaration identity and declaration index share one owner",
        );
        let containing_scope = self
            .module_scope_for(draft.module())
            .expect("a checked foreign module retains its root scope");
        assert_eq!(
            containing_scope,
            draft.declaration_scope(),
            "a validated foreign draft retains its exact module-root scope",
        );
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: draft.code_block_index(),
                span: draft.declaration_span(),
            },
            kind: IndexedSyntaxKind::ForeignFunctionDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        let declaration = self.reference_to_content(content_id);

        self.bindings.push(DeclBinding {
            origin: SyntaxDeclarationSite::new(
                draft.domain(),
                draft.code_block_index(),
                containing_scope,
            )
            .origin(syntax_id),
            module: draft.module(),
            name: DeclName::named(draft.name(), Some(draft.name_span())),
            containing_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::ForeignFunction(ForeignFunctionDeclContent {
                foreign_function,
                signature: draft.signature().clone(),
            }),
        });
        self.insert_binding_into_scope(binding_id);
        declaration
    }

    /// Binds one validated intrinsic claim and its checked source signature.
    ///
    /// The caller validates every required signature before invoking this
    /// operation, so no partial callable registry can become visible through
    /// successful semantic output. The declaration content retains
    /// source-derived checked evidence independently of the intrinsic's static
    /// compiler contract.
    pub(crate) fn bind_kernel_intrinsic(
        &mut self,
        claim: CheckedKernelIntrinsicClaim<'_>,
    ) -> BoundKernelIntrinsicDeclaration {
        assert!(
            claim.belongs_to_program(self.program),
            "kernel intrinsic binding requires same-program checked evidence"
        );
        let intrinsic = claim.intrinsic();
        let declaration = claim.declaration();
        let function_declaration = claim.function_declaration();
        let checked_signature = claim.checked_signature().clone();
        assert_eq!(
            function_declaration.signature().name().text(),
            intrinsic.declaration_name(),
            "kernel intrinsic binding requires a validated declaration name"
        );
        let syntax_id = SyntaxID::new(self.program, self.syntaxes.len());
        self.syntaxes.push(IndexedSyntax {
            origin: SourceSyntaxOrigin {
                code_block_index: 0,
                span: declaration.span(),
            },
            kind: IndexedSyntaxKind::KernelFunctionDeclaration,
        });
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());

        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Kernel(syntax_id),
            module: self
                .scope(self.kernel_scope)
                .expect("the kernel binding scope resolves")
                .owning_module(),
            name: DeclName::named(
                function_declaration.signature().name().text(),
                Some(function_declaration.signature().name().span()),
            ),
            containing_scope: self.kernel_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::KernelIntrinsic(KernelIntrinsicDeclContent {
                intrinsic,
                checked_signature,
            }),
        });
        self.insert_binding_into_scope(binding_id);
        BoundKernelIntrinsicDeclaration::new(
            self.program,
            intrinsic,
            self.reference_to_content(content_id),
        )
    }

    #[cfg(test)]
    fn append_synthesized_generic_parameter(
        &mut self,
        generic_content: DeclContentID,
        parent: DeclBindingID,
        role: SynthesizedDeclRole,
        name: &str,
        anchor: Option<Span>,
    ) -> DeclBindingID {
        assert!(
            !name.is_empty(),
            "a named synthesized parameter requires a nonempty spelling"
        );
        let parent_binding = self
            .binding(parent)
            .expect("a synthesized declaration requires a same-program parent");
        let module = parent_binding.module();
        let (ordinal, annotation_scope) = {
            let generic = self
                .content(generic_content)
                .expect("a synthesized generic parameter requires existing generic content");
            assert_eq!(
                generic.binding(),
                parent,
                "the generic content must belong to the synthesized parameter's parent"
            );
            assert_eq!(
                parent_binding.outermost_content(),
                generic_content,
                "the synthesized parameter parent must expose the generic content being extended"
            );
            let DeclContentKind::Generic(generic) = generic.kind() else {
                panic!("a synthesized generic parameter can extend only generic content");
            };

            (generic.parameters().len(), generic.parameter_scope())
        };

        let visible_scope = self.allocate_scope(Some(annotation_scope));
        let binding_id = DeclBindingID::new(self.program, self.bindings.len());
        let content_id = DeclContentID::new(self.program, self.contents.len());
        self.bindings.push(DeclBinding {
            origin: DeclOrigin::Synthesized(SynthesizedDeclOrigin::new(parent, role, anchor)),
            module,
            name: DeclName::named(name, None),
            containing_scope: visible_scope,
            outermost_content: content_id,
        });
        self.contents.push(DeclContent {
            binding: binding_id,
            outer_content: None,
            kind: DeclContentKind::GenericParameter(GenericParameterDeclContent {
                generic_content,
                ordinal,
                annotation_scope,
            }),
        });

        let DeclContentKind::Generic(generic) = &mut self.contents[generic_content.index()].kind
        else {
            unreachable!("generic content was validated before arena extension");
        };
        generic.parameters.push(binding_id);
        generic.parameter_scope = visible_scope;
        self.insert_binding_into_scope(binding_id);

        binding_id
    }

    fn insert_binding_into_scope(&mut self, binding: DeclBindingID) {
        let (scope, name) = {
            let binding = self
                .binding(binding)
                .expect("scope insertion requires an indexed same-program binding");
            let name = match binding.name() {
                DeclName::Anonymous => None,
                DeclName::Named(name) => {
                    assert!(
                        !name.text().is_empty(),
                        "a named binding requires a nonempty lookup spelling"
                    );
                    match binding.origin() {
                        DeclOrigin::Source(_)
                        | DeclOrigin::Prelude(_)
                        | DeclOrigin::Kernel(_)
                        | DeclOrigin::Core(_)
                        | DeclOrigin::TargetFacility(_) => {
                            assert!(
                                name.written_span().is_some(),
                                "a named source-backed binding requires a written name span"
                            )
                        }
                        DeclOrigin::Synthesized(_) => {
                            assert!(
                                name.written_span().is_none(),
                                "a named synthesized binding cannot have a written name span"
                            )
                        }
                    }

                    Some(name.text().to_owned())
                }
            };

            (binding.containing_scope(), name)
        };
        let Some(name) = name else {
            return;
        };
        let bucket = self.scopes[scope.index()].names.entry(name).or_default();
        assert!(
            !bucket.contains(&binding),
            "one binding should enter a lexical scope at most once"
        );
        bucket.push(binding);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CheckedKernelIntrinsicParameter, CompileTimeTermStore, ConcreteValue, ConformanceWitnessID,
        GenericConformanceRequirementRef, TypeStore,
    };
    use lace_literate::TokenRange;
    use lace_source::{BytePosition, SourceManager};
    use lace_syntax::{DeclarationSyntax, ModuleSyntax, StructBodyElementSyntax};

    fn declaration_index() -> (TypeStore, DeclarationIndex) {
        let program = SemanticProgramID::fresh();
        let types = TypeStore::new(program);
        let declarations = DeclarationIndex::new(program);

        (types, declarations)
    }

    #[test]
    #[should_panic(expected = "kernel primitive binding requires a same-program type store")]
    fn kernel_primitive_binding_rejects_a_foreign_type_store() {
        let (_, mut declarations) = declaration_index();
        let foreign_types = TypeStore::new(SemanticProgramID::fresh());
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse for owner validation");
        let validated = crate::kernel::ValidatedKernelSyntax::validate(
            crate::KernelSyntaxInput::new(kernel.module()),
        )
        .expect("the standard kernel should pass structural validation");

        declarations.bind_kernel_primitive_type(
            validated.claim(KernelPrimitiveTypeRole::Int32),
            &foreign_types,
        );
    }

    #[test]
    #[should_panic(expected = "kernel intrinsic binding requires same-program checked evidence")]
    fn kernel_intrinsic_binding_rejects_foreign_checked_evidence() {
        let (_, mut declarations) = declaration_index();
        let foreign_program = SemanticProgramID::fresh();
        let foreign_types = TypeStore::new(foreign_program);
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse for owner validation");
        let validated = crate::kernel::ValidatedKernelSyntax::validate(
            crate::KernelSyntaxInput::new(kernel.module()),
        )
        .expect("the standard kernel should pass structural validation");
        let intrinsic = KernelIntrinsic::WidenInt32ToInt;
        let checked_signature = CheckedKernelIntrinsicSignature::new(
            vec![CheckedKernelIntrinsicParameter::new(
                None,
                foreign_types.int32(),
            )],
            foreign_types.int(),
        );
        let checked_claim = crate::kernel::CheckedKernelIntrinsicClaim::new(
            foreign_program,
            validated.intrinsic_claim(intrinsic),
            checked_signature,
            &foreign_types,
        );

        declarations.bind_kernel_intrinsic(checked_claim);
    }

    fn synthetic_declaration(program: SemanticProgramID, index: usize) -> DeclRef {
        DeclRef::new(
            DeclContentID::new(program, index),
            SubstitutionEnvironmentID::new(program, 0),
        )
    }

    #[test]
    fn kernel_registries_derive_slots_from_bound_roles_not_input_order() {
        let program = SemanticProgramID::fresh();
        let primitive_declarations: [DeclRef; KernelPrimitiveTypeRole::ALL.len()] =
            std::array::from_fn(|index| synthetic_declaration(program, index));
        let primitive_bindings = [
            BoundKernelPrimitiveDeclaration::new(
                program,
                KernelPrimitiveTypeRole::Int32,
                primitive_declarations[4],
            ),
            BoundKernelPrimitiveDeclaration::new(
                program,
                KernelPrimitiveTypeRole::Bool,
                primitive_declarations[2],
            ),
            BoundKernelPrimitiveDeclaration::new(
                program,
                KernelPrimitiveTypeRole::Type,
                primitive_declarations[0],
            ),
            BoundKernelPrimitiveDeclaration::new(
                program,
                KernelPrimitiveTypeRole::Int,
                primitive_declarations[3],
            ),
            BoundKernelPrimitiveDeclaration::new(
                program,
                KernelPrimitiveTypeRole::Unit,
                primitive_declarations[1],
            ),
        ];
        let primitives = crate::KernelPrimitiveTypeDeclarations::new(program, primitive_bindings);

        let tuple_declaration = synthetic_declaration(program, 5);
        let structural_types = crate::KernelStructuralTypeDeclarations::new(
            program,
            [BoundKernelStructuralTypeDeclaration::new(
                program,
                KernelStructuralTypeRole::Tuple,
                tuple_declaration,
            )],
        );

        let intrinsic_declarations: [DeclRef; KernelIntrinsic::ALL.len()] =
            std::array::from_fn(|index| synthetic_declaration(program, index + 6));
        let intrinsic_bindings = [
            BoundKernelIntrinsicDeclaration::new(
                program,
                KernelIntrinsic::SignedLessThanInt,
                intrinsic_declarations[9],
            ),
            BoundKernelIntrinsicDeclaration::new(
                program,
                KernelIntrinsic::SignedLessThanInt32,
                intrinsic_declarations[6],
            ),
            BoundKernelIntrinsicDeclaration::new(
                program,
                KernelIntrinsic::CheckedMultiplyInt32,
                intrinsic_declarations[3],
            ),
            BoundKernelIntrinsicDeclaration::new(
                program,
                KernelIntrinsic::WidenInt32ToInt,
                intrinsic_declarations[0],
            ),
            BoundKernelIntrinsicDeclaration::new(
                program,
                KernelIntrinsic::CheckedMultiplyInt,
                intrinsic_declarations[11],
            ),
            BoundKernelIntrinsicDeclaration::new(
                program,
                KernelIntrinsic::Trap,
                intrinsic_declarations[10],
            ),
            BoundKernelIntrinsicDeclaration::new(
                program,
                KernelIntrinsic::CheckedAddInt32,
                intrinsic_declarations[1],
            ),
            BoundKernelIntrinsicDeclaration::new(
                program,
                KernelIntrinsic::CheckedSubtractInt32,
                intrinsic_declarations[2],
            ),
            BoundKernelIntrinsicDeclaration::new(
                program,
                KernelIntrinsic::CheckedRemainderInt32,
                intrinsic_declarations[5],
            ),
            BoundKernelIntrinsicDeclaration::new(
                program,
                KernelIntrinsic::CheckedDivideInt32,
                intrinsic_declarations[4],
            ),
            BoundKernelIntrinsicDeclaration::new(
                program,
                KernelIntrinsic::CheckedAddInt,
                intrinsic_declarations[7],
            ),
            BoundKernelIntrinsicDeclaration::new(
                program,
                KernelIntrinsic::CheckedSubtractInt,
                intrinsic_declarations[8],
            ),
        ];
        let intrinsics = crate::KernelIntrinsicDeclarations::new(program, intrinsic_bindings);

        for (index, role) in KernelPrimitiveTypeRole::ALL.iter().copied().enumerate() {
            assert_eq!(primitives.declaration(role), primitive_declarations[index]);
        }
        assert_eq!(
            structural_types.declaration(KernelStructuralTypeRole::Tuple),
            tuple_declaration
        );
        for (index, intrinsic) in KernelIntrinsic::ALL.iter().copied().enumerate() {
            assert_eq!(
                intrinsics.declaration(intrinsic),
                intrinsic_declarations[index]
            );
        }
    }

    #[test]
    #[should_panic(expected = "a structural type registry rejects foreign-program bindings")]
    fn structural_type_registry_rejects_foreign_bound_evidence() {
        let program = SemanticProgramID::fresh();
        let foreign_program = SemanticProgramID::fresh();
        let foreign_binding = BoundKernelStructuralTypeDeclaration::new(
            foreign_program,
            KernelStructuralTypeRole::Tuple,
            synthetic_declaration(foreign_program, 0),
        );

        crate::KernelStructuralTypeDeclarations::new(program, [foreign_binding]);
    }

    #[test]
    #[should_panic(expected = "a primitive registry rejects duplicate role bindings")]
    fn primitive_registry_rejects_duplicate_bound_role_evidence() {
        let program = SemanticProgramID::fresh();
        let bindings = std::array::from_fn(|index| {
            let role = if index == 1 {
                KernelPrimitiveTypeRole::Type
            } else {
                KernelPrimitiveTypeRole::ALL[index]
            };
            BoundKernelPrimitiveDeclaration::new(
                program,
                role,
                synthetic_declaration(program, index),
            )
        });

        crate::KernelPrimitiveTypeDeclarations::new(program, bindings);
    }

    #[test]
    fn generic_function_content_and_parameters_have_their_distinct_owners() {
        let (_, mut declarations) = declaration_index();
        let function_syntax = parse_function(
            "func identity<T: Type, N: Int, V: T>(value: V) -> T { return value }\n",
        );
        let indexed = declarations.index_function(7, &function_syntax);
        let binding_id = indexed.binding();
        let binding = declarations.binding(binding_id).unwrap();
        let generic_id = binding.outermost_content();
        let generic = declarations.content(generic_id).unwrap();
        let DeclContentKind::Generic(generic_kind) = generic.kind() else {
            panic!("the binding should denote its outer generic content");
        };
        let function_id = generic_kind.inner_content();
        let function_content = declarations.content(function_id).unwrap();

        assert_eq!(generic.binding(), binding_id);
        assert_eq!(function_content.binding(), binding_id);
        assert_eq!(function_content.outer_content(), Some(generic_id));
        assert!(matches!(binding.origin(), DeclOrigin::Source(_)));
        assert_eq!(indexed.exposed_content(), generic_id);
        assert_eq!(indexed.function_content(), function_id);
        assert_eq!(indexed.generic_content(), Some(generic_id));
        assert_eq!(indexed.signature_scope(), generic_kind.parameter_scope());
        assert!(matches!(
            function_content.kind(),
            DeclContentKind::Function(_)
        ));

        let parameter_syntax = generic_parameter_syntax(&function_syntax);
        assert_eq!(generic_kind.parameters().len(), parameter_syntax.len());

        for (ordinal, (parameter_binding_id, parameter_syntax)) in generic_kind
            .parameters()
            .iter()
            .copied()
            .zip(parameter_syntax)
            .enumerate()
        {
            let parameter_binding = declarations.binding(parameter_binding_id).unwrap();
            let parameter_content = declarations
                .content(parameter_binding.outermost_content())
                .unwrap();
            let DeclContentKind::GenericParameter(parameter_kind) = parameter_content.kind() else {
                panic!("a generic parameter binding should expose parameter content");
            };
            let DeclOrigin::Source(parameter_syntax_id) = parameter_binding.origin() else {
                panic!("a source generic parameter should have a syntax origin");
            };
            let indexed_syntax = declarations.syntax(parameter_syntax_id).unwrap();

            assert_ne!(parameter_binding_id, binding_id);
            assert_eq!(parameter_content.binding(), parameter_binding_id);
            assert_eq!(parameter_content.outer_content(), None);
            assert_eq!(parameter_kind.generic_content(), generic_id);
            assert_eq!(parameter_kind.ordinal(), ordinal);
            assert_eq!(indexed_syntax.kind(), IndexedSyntaxKind::GenericParameter);
            assert_eq!(indexed_syntax.origin().code_block_index(), 7);
            assert_eq!(indexed_syntax.origin().span(), parameter_syntax.span());
            assert_eq!(
                parameter_binding.name().written_span(),
                Some(parameter_syntax.name().span())
            );
        }
    }

    #[test]
    fn generic_parameter_scopes_form_frozen_telescope_prefixes() {
        let (_, mut declarations) = declaration_index();
        let function =
            parse_function("func project<T: Type, N: Int, V: T>(value: V) -> T { return value }\n");
        let indexed = declarations.index_function(0, &function);
        let generic_id = indexed.generic_content().unwrap();
        let generic = declarations.content(generic_id).unwrap();
        let DeclContentKind::Generic(generic_kind) = generic.kind() else {
            panic!("a generic source function should expose generic content");
        };
        let parameter_names = ["T", "N", "V"];
        let mut expected_annotation_scope = declarations.module_scope();

        for (ordinal, parameter_binding_id) in generic_kind.parameters().iter().copied().enumerate()
        {
            let parameter_binding = declarations.binding(parameter_binding_id).unwrap();
            let parameter_content = declarations
                .content(parameter_binding.outermost_content())
                .unwrap();
            let DeclContentKind::GenericParameter(parameter_kind) = parameter_content.kind() else {
                panic!("the telescope should contain only generic parameters");
            };

            assert_eq!(parameter_kind.annotation_scope(), expected_annotation_scope);
            assert_eq!(
                declarations
                    .scope(parameter_binding.containing_scope())
                    .unwrap()
                    .parent(),
                Some(expected_annotation_scope)
            );

            for earlier_name in &parameter_names[..ordinal] {
                assert!(matches!(
                    declarations.lookup(parameter_kind.annotation_scope(), earlier_name),
                    NameLookup::Unique(_)
                ));
            }
            for unavailable_name in &parameter_names[ordinal..] {
                assert_eq!(
                    declarations.lookup(parameter_kind.annotation_scope(), unavailable_name),
                    NameLookup::NotFound
                );
            }

            let NameLookup::Unique(candidate) = declarations.lookup(
                parameter_binding.containing_scope(),
                parameter_names[ordinal],
            ) else {
                panic!("a parameter should become visible in its own prefix scope");
            };
            assert_eq!(
                candidate.declaration().content(),
                parameter_binding.outermost_content()
            );

            expected_annotation_scope = parameter_binding.containing_scope();
        }

        assert_eq!(generic_kind.parameter_scope(), expected_annotation_scope);
        assert_eq!(indexed.signature_scope(), expected_annotation_scope);
    }

    #[test]
    fn some_only_function_gets_one_anonymous_generic_binder() {
        let (_, mut declarations) = declaration_index();
        let function =
            parse_function("func inspect(value: some Printable) -> Int32 { return 0 }\n");
        let indexed = declarations.index_function(13, &function);
        let generic_id = indexed
            .generic_content()
            .expect("a some-only function should expose generic content");
        let generic = declarations.content(generic_id).unwrap();
        let DeclContentKind::Generic(generic_kind) = generic.kind() else {
            panic!("the function binding should expose its synthesized generic wrapper");
        };
        let [opaque_binding_id] = generic_kind.parameters() else {
            panic!("one some occurrence should introduce one generic binder");
        };
        let opaque_binding = declarations.binding(*opaque_binding_id).unwrap();
        let DeclOrigin::Synthesized(origin) = opaque_binding.origin() else {
            panic!("the hidden binder should retain synthesized provenance");
        };
        let ExpressionSyntax::Some(some) = function.parameters().parameters()[0]
            .type_expression()
            .unwrap()
        else {
            panic!("the fixture should retain its some prefix");
        };

        assert_eq!(indexed.exposed_content(), generic_id);
        assert_eq!(generic_kind.inner_content(), indexed.function_content());
        assert_eq!(origin.parent(), indexed.binding());
        assert_eq!(
            origin.role(),
            SynthesizedDeclRole::ArgumentPositionSomeTypeParameter {
                parameter_ordinal: 0,
            }
        );
        assert_eq!(origin.diagnostic_anchor(), Some(some.span()));
        assert_eq!(opaque_binding.name(), &DeclName::Anonymous);
        assert_eq!(
            declarations.declaration_span_for_binding(*opaque_binding_id),
            None
        );
        assert_eq!(
            declarations.diagnostic_span_for_binding(*opaque_binding_id),
            Some(some.span())
        );

        let function_content = declarations.content(indexed.function_content()).unwrap();
        let DeclContentKind::Function(function_kind) = function_content.kind() else {
            panic!("the generic wrapper should contain function content");
        };
        let runtime_binding = declarations.binding(function_kind.parameters()[0]).unwrap();
        let runtime_content = declarations
            .content(runtime_binding.outermost_content())
            .unwrap();
        let DeclContentKind::FunctionParameter(runtime_parameter) = runtime_content.kind() else {
            panic!("the runtime parameter should retain parameter content");
        };
        assert_eq!(
            runtime_parameter.opaque_type_parameter(),
            Some(*opaque_binding_id)
        );
        assert_eq!(indexed.signature_scope(), generic_kind.parameter_scope());
        assert_eq!(
            declarations
                .scope(function_kind.body_scope())
                .unwrap()
                .parent(),
            Some(indexed.signature_scope())
        );
    }

    #[test]
    fn each_some_parameter_appends_a_fresh_binder_after_written_parameters() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function(
            "func combine<T: Type>(left: some Marker, exact: T, right: some Marker) -> T { return exact }\n",
        );
        let indexed = declarations.index_function(0, &function);
        let generic = declarations
            .content(indexed.generic_content().unwrap())
            .unwrap();
        let DeclContentKind::Generic(generic_kind) = generic.kind() else {
            panic!("the function should retain one combined generic telescope");
        };
        let [written, left_opaque, right_opaque] = generic_kind.parameters() else {
            panic!("the written binder should precede both hidden binders");
        };
        assert_ne!(left_opaque, right_opaque);
        assert_eq!(
            declarations.binding(*written).unwrap().name().text(),
            Some("T")
        );
        assert_eq!(
            declarations.binding(*left_opaque).unwrap().name(),
            &DeclName::Anonymous
        );
        assert_eq!(
            declarations.binding(*right_opaque).unwrap().name(),
            &DeclName::Anonymous
        );

        let function_content = declarations.content(indexed.function_content()).unwrap();
        let DeclContentKind::Function(function_kind) = function_content.kind() else {
            panic!("the generic wrapper should contain function content");
        };
        let opaque_parameters = function_kind
            .parameters()
            .iter()
            .map(|binding| {
                let content = declarations
                    .binding(*binding)
                    .and_then(|binding| declarations.content(binding.outermost_content()))
                    .expect("each runtime parameter should resolve");
                let DeclContentKind::FunctionParameter(parameter) = content.kind() else {
                    panic!("each runtime binding should expose parameter content");
                };
                parameter.opaque_type_parameter()
            })
            .collect::<Vec<_>>();
        assert_eq!(
            opaque_parameters,
            vec![Some(*left_opaque), None, Some(*right_opaque)]
        );

        for (expected_ordinal, binding) in [left_opaque, right_opaque].into_iter().enumerate() {
            let content = declarations
                .content(declarations.binding(*binding).unwrap().outermost_content())
                .unwrap();
            let DeclContentKind::GenericParameter(parameter) = content.kind() else {
                panic!("a hidden binder should expose generic-parameter content");
            };
            assert_eq!(
                parameter.generic_content(),
                indexed.generic_content().unwrap()
            );
            assert_eq!(parameter.ordinal(), expected_ordinal + 1);
        }
    }

    #[test]
    fn runtime_parameters_have_exact_identity_and_one_function_owned_body_scope() {
        let (_, mut declarations) = declaration_index();
        let function =
            parse_function("func project<T: Type>(value: T, count: Int32) -> T { return value }\n");
        let indexed = declarations.index_function(11, &function);
        let function_content = declarations.content(indexed.function_content()).unwrap();
        let DeclContentKind::Function(function_kind) = function_content.kind() else {
            panic!("the inner callable should expose function content");
        };
        let body_scope = function_kind.body_scope();
        let runtime_parameter_syntax = function.parameters().parameters();

        assert_eq!(
            declarations.scope(body_scope).unwrap().parent(),
            Some(indexed.signature_scope())
        );
        assert_eq!(
            function_kind.parameters().len(),
            runtime_parameter_syntax.len()
        );
        assert!(matches!(
            declarations.lookup(body_scope, "T"),
            NameLookup::Unique(_)
        ));

        for (ordinal, (parameter_binding_id, parameter_syntax)) in function_kind
            .parameters()
            .iter()
            .copied()
            .zip(runtime_parameter_syntax)
            .enumerate()
        {
            let parameter_binding = declarations.binding(parameter_binding_id).unwrap();
            let parameter_content = declarations
                .content(parameter_binding.outermost_content())
                .unwrap();
            let DeclContentKind::FunctionParameter(parameter_kind) = parameter_content.kind()
            else {
                panic!("a runtime parameter should expose function-parameter content");
            };
            let DeclOrigin::Source(parameter_syntax_id) = parameter_binding.origin() else {
                panic!("a source runtime parameter should retain a syntax origin");
            };
            let indexed_syntax = declarations.syntax(parameter_syntax_id).unwrap();

            assert_eq!(parameter_binding.containing_scope(), body_scope);
            assert_eq!(
                parameter_binding.name().text(),
                Some(parameter_syntax.internal_name().text())
            );
            assert_eq!(
                parameter_binding.name().written_span(),
                Some(parameter_syntax.internal_name().span())
            );
            assert_eq!(
                declarations.declaration_span_for_binding(parameter_binding_id),
                Some(parameter_syntax.span())
            );
            assert_eq!(parameter_content.binding(), parameter_binding_id);
            assert_eq!(parameter_content.outer_content(), None);
            assert_eq!(
                parameter_kind.function_content(),
                indexed.function_content()
            );
            assert_eq!(parameter_kind.ordinal(), ordinal);
            assert_eq!(indexed_syntax.kind(), IndexedSyntaxKind::FunctionParameter);
            assert_eq!(indexed_syntax.origin().code_block_index(), 11);
            assert_eq!(indexed_syntax.origin().span(), parameter_syntax.span());

            let NameLookup::Unique(candidate) =
                declarations.lookup(body_scope, parameter_syntax.internal_name().text())
            else {
                panic!("each distinct runtime parameter should resolve in the body scope");
            };
            assert_eq!(
                candidate.declaration().content(),
                parameter_binding.outermost_content()
            );
        }
    }

    #[test]
    fn duplicate_runtime_parameter_names_share_one_overload_bucket() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function(
            "func duplicate(value: Int32, value: Int32) -> Int32 { return value }\n",
        );
        let indexed = declarations.index_function(0, &function);
        let function_content = declarations.content(indexed.function_content()).unwrap();
        let DeclContentKind::Function(function_kind) = function_content.kind() else {
            panic!("the declaration should expose function content");
        };
        let NameLookup::Overloaded(parameters) =
            declarations.lookup(function_kind.body_scope(), "value")
        else {
            panic!("same-name runtime parameters should remain distinct candidates");
        };

        assert_eq!(parameters.candidates().len(), 2);
        assert_ne!(
            parameters.candidates()[0].declaration().content(),
            parameters.candidates()[1].declaration().content()
        );
    }

    #[test]
    fn nongeneric_functions_keep_their_direct_content_and_module_scope() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function("func value() -> Int32 { return 0 }\n");
        let indexed = declarations.index_function(0, &function);

        assert_eq!(indexed.exposed_content(), indexed.function_content());
        assert_eq!(indexed.generic_content(), None);
        assert_eq!(indexed.signature_scope(), declarations.module_scope());

        let binding = declarations.binding(indexed.binding()).unwrap();
        let content = declarations.content(indexed.function_content()).unwrap();

        assert_eq!(binding.outermost_content(), indexed.function_content());
        assert_eq!(content.binding(), indexed.binding());
        assert_eq!(content.outer_content(), None);
        let DeclContentKind::Function(function_kind) = content.kind() else {
            panic!("the declaration should expose function content");
        };
        assert!(function_kind.parameters().is_empty());
        assert_eq!(
            declarations
                .scope(function_kind.body_scope())
                .unwrap()
                .parent(),
            Some(declarations.module_scope())
        );
    }

    #[test]
    fn structs_publish_one_type_binding_while_fields_remain_syntax_only() {
        let program = SemanticProgramID::fresh();
        let structure = StructID::new(program, 0);
        let mut types = TypeStore::new(program);
        let mut declarations = DeclarationIndex::new(program);
        let syntax = parse_struct("struct Point { let x: Int32\n var y: Int32\n }\n");
        let indexed = declarations.index_struct(5, structure, &syntax);
        let declaration = declarations.reference_to_content(indexed.content());
        let selection = declarations
            .select_struct_type(structure, declaration)
            .expect("the direct test struct should select its exact inner content");
        let mut terms = CompileTimeTermStore::new();
        let checked_type = types.intern_struct_type(
            selection,
            crate::type_presentation::CanonicalTypeName::for_test("Point"),
            &mut terms,
        );
        let binding_count_before_fields = declarations.bindings.len();
        let content_count_before_fields = declarations.contents.len();
        let fields = syntax
            .body()
            .elements()
            .iter()
            .map(|element| {
                let StructBodyElementSyntax::StoredField(field) = element else {
                    panic!("the struct fixture should contain only direct stored fields");
                };
                field.as_ref()
            })
            .collect::<Vec<_>>();

        let first_field_syntax = declarations.register_stored_field_syntax(11, fields[0]);
        let second_field_syntax = declarations.register_stored_field_syntax(17, fields[1]);

        assert_eq!(
            declarations.syntax(indexed.syntax()),
            Some(&IndexedSyntax {
                origin: SourceSyntaxOrigin {
                    code_block_index: 5,
                    span: syntax.span(),
                },
                kind: IndexedSyntaxKind::StructDeclaration,
            })
        );
        let binding = declarations
            .binding(indexed.binding())
            .expect("the nominal type binding should resolve");
        let content = declarations
            .content(indexed.content())
            .expect("the nominal type content should resolve");
        let DeclContentKind::Struct(struct_content) = content.kind() else {
            panic!("the struct binding should expose nominal struct content");
        };
        assert_eq!(binding.name().text(), Some("Point"));
        assert_eq!(binding.name().written_span(), Some(syntax.name().span()));
        assert_eq!(binding.outermost_content(), indexed.content());
        assert_eq!(content.binding(), indexed.binding());
        assert_eq!(content.outer_content(), None);
        assert_eq!(struct_content.struct_id(), structure);
        assert_eq!(
            types.struct_type_for_declaration(structure, declaration),
            Some(checked_type),
        );

        let NameLookup::Unique(candidate) =
            declarations.lookup(declarations.module_scope(), "Point")
        else {
            panic!("the struct name should participate in ordinary type lookup");
        };
        assert_eq!(candidate.declaration().content(), indexed.content());

        for (field_syntax, code_block_index, field) in [
            (first_field_syntax, 11, fields[0]),
            (second_field_syntax, 17, fields[1]),
        ] {
            let indexed_field = declarations
                .syntax(field_syntax)
                .expect("the field occurrence should retain indexed syntax");
            assert_eq!(
                indexed_field.kind(),
                IndexedSyntaxKind::StoredFieldDeclaration
            );
            assert_eq!(indexed_field.origin().code_block_index(), code_block_index);
            assert_eq!(indexed_field.origin().span(), field.span());
            assert_eq!(
                declarations.lookup(declarations.module_scope(), field.name().text()),
                NameLookup::NotFound,
                "a stored field must not become a lexical declaration binding"
            );
        }
        assert_eq!(declarations.bindings.len(), binding_count_before_fields);
        assert_eq!(declarations.contents.len(), content_count_before_fields);
    }

    #[test]
    fn declaration_index_constructor_allocates_scopes_without_kernel_bindings() {
        let (_, declarations) = declaration_index();

        assert_eq!(
            declarations.lookup(declarations.kernel_scope(), "Int32"),
            NameLookup::NotFound,
            "trusted syntax validation must precede primitive binding"
        );
        assert_eq!(
            declarations.lookup(
                declarations.prelude_scope(),
                KernelIntrinsic::WidenInt32ToInt.declaration_name()
            ),
            NameLookup::NotFound,
            "the scopes-only constructor must not synthesize kernel callables"
        );
    }

    #[test]
    fn prelude_syntax_uses_prelude_provenance_and_is_visible_only_inward() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function("func prelude_identity<T>(value: T) -> T { return value }\n");
        let indexed = declarations.index_function_in_domain(
            DeclarationSyntaxDomain::Prelude,
            17,
            declarations.prelude_scope(),
            &function,
        );
        let binding = declarations.binding(indexed.binding()).unwrap();
        let DeclOrigin::Prelude(function_syntax_id) = binding.origin() else {
            panic!("a prelude function should retain prelude syntax provenance");
        };

        assert_eq!(binding.containing_scope(), declarations.prelude_scope());
        assert_eq!(binding.name().text(), Some("prelude_identity"));
        assert_eq!(binding.name().written_span(), Some(function.name().span()));
        assert_eq!(
            declarations
                .syntax(function_syntax_id)
                .unwrap()
                .origin()
                .code_block_index(),
            17
        );
        assert_eq!(
            declarations.lookup(declarations.kernel_scope(), "prelude_identity"),
            NameLookup::NotFound
        );
        assert!(matches!(
            declarations.lookup(declarations.prelude_scope(), "prelude_identity"),
            NameLookup::Unique(_)
        ));
        assert!(matches!(
            declarations.lookup(declarations.module_scope(), "prelude_identity"),
            NameLookup::Unique(_)
        ));

        let generic = declarations
            .content(indexed.generic_content().unwrap())
            .unwrap();
        let DeclContentKind::Generic(generic) = generic.kind() else {
            panic!("the prelude function should retain its generic wrapper");
        };
        let parameter = declarations.binding(generic.parameters()[0]).unwrap();
        assert!(matches!(parameter.origin(), DeclOrigin::Prelude(_)));
        let parameter_content = declarations.content(parameter.outermost_content()).unwrap();
        let DeclContentKind::GenericParameter(parameter_content) = parameter_content.kind() else {
            panic!("the prelude telescope should contain a generic parameter");
        };
        assert_eq!(
            parameter_content.annotation_scope(),
            declarations.prelude_scope()
        );
    }

    #[test]
    fn prelude_domain_reaches_every_written_declaration_in_nested_graphs() {
        let (_, mut declarations) = declaration_index();
        let module = parse_module(
            "alias PreludeAlias = Int32\n\
             func prelude_function<T: Type>(value: T) -> T { return value }\n\
             interface PreludeInterface<Destination: Type> {\n\
                 func transform<Local: Type>(this, value: Local) -> Destination\n\
             }\n\
             implement<Outer: Type> Int32 {\n\
                 alias NestedAlias = Int32\n\
                 func nested_function<Inner: Type>(value: Inner) -> Inner { return value }\n\
                 interface NestedInterface { func inspect(this) }\n\
                 implement<N: Int32> Int32 {\n\
                     func deeply_nested() -> Int32 { return 0 }\n\
                 }\n\
             }\n",
        );
        let [DeclarationSyntax::Alias(alias), DeclarationSyntax::Function(function), DeclarationSyntax::Interface(interface), DeclarationSyntax::Implementation(implementation_syntax)] =
            module.declarations()
        else {
            panic!("the fixture should contain every top-level declaration kind");
        };
        let prelude_scope = declarations.prelude_scope();
        let code_block_index = 31;

        let (_, alias_binding, _) = declarations.index_alias_in_domain(
            DeclarationSyntaxDomain::Prelude,
            code_block_index,
            prelude_scope,
            alias,
        );
        let function = declarations.index_function_in_domain(
            DeclarationSyntaxDomain::Prelude,
            code_block_index,
            prelude_scope,
            function,
        );
        let interface = declarations
            .index_interface_in_domain(
                DeclarationSyntaxDomain::Prelude,
                code_block_index,
                prelude_scope,
                interface,
            )
            .expect("the prelude interface should have a valid telescope");
        let implementation = declarations.index_implementation_in_domain(
            DeclarationSyntaxDomain::Prelude,
            code_block_index,
            prelude_scope,
            implementation_syntax,
        );

        assert_prelude_binding(&declarations, alias_binding, code_block_index);
        assert_function_written_in_prelude(&declarations, function, code_block_index);
        assert_interface_written_in_prelude(&declarations, &interface, code_block_index);
        assert_implementation_written_in_prelude(&declarations, implementation, code_block_index);

        let [DeclarationSyntax::Alias(nested_alias), DeclarationSyntax::Function(nested_function), DeclarationSyntax::Interface(nested_interface), DeclarationSyntax::Implementation(nested_implementation_syntax)] =
            implementation_syntax.body().declarations()
        else {
            panic!("the implementation should contain every nested declaration kind");
        };
        let member_scope = implementation.member_scope();
        let (_, nested_alias_binding, _) = declarations.index_alias_in_domain(
            DeclarationSyntaxDomain::Prelude,
            code_block_index,
            member_scope,
            nested_alias,
        );
        let nested_function = declarations.index_function_in_domain(
            DeclarationSyntaxDomain::Prelude,
            code_block_index,
            member_scope,
            nested_function,
        );
        let nested_interface = declarations
            .index_interface_in_domain(
                DeclarationSyntaxDomain::Prelude,
                code_block_index,
                member_scope,
                nested_interface,
            )
            .expect("the nested prelude interface should index");
        let nested_implementation = declarations.index_implementation_in_domain(
            DeclarationSyntaxDomain::Prelude,
            code_block_index,
            member_scope,
            nested_implementation_syntax,
        );

        assert_prelude_binding(&declarations, nested_alias_binding, code_block_index);
        assert_function_written_in_prelude(&declarations, nested_function, code_block_index);
        assert_interface_written_in_prelude(&declarations, &nested_interface, code_block_index);
        assert_implementation_written_in_prelude(
            &declarations,
            nested_implementation,
            code_block_index,
        );

        let [DeclarationSyntax::Function(deep_function)] =
            nested_implementation_syntax.body().declarations()
        else {
            panic!("the nested implementation should contain one function");
        };
        let deep_function = declarations.index_function_in_domain(
            DeclarationSyntaxDomain::Prelude,
            code_block_index,
            nested_implementation.member_scope(),
            deep_function,
        );
        assert_function_written_in_prelude(&declarations, deep_function, code_block_index);
    }

    #[test]
    fn anonymous_bindings_keep_identity_without_entering_lexical_lookup() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function("func hidden() -> Int32 { return 0 }\n");
        let indexed = declarations.index_function(0, &function);
        let binding_id = indexed.binding();
        let module_scope = declarations.module_scope();

        declarations.scopes[module_scope.index()]
            .names
            .remove("hidden");
        declarations.bindings[binding_id.index()].name = DeclName::Anonymous;
        declarations.insert_binding_into_scope(binding_id);

        assert_eq!(
            declarations.lookup(module_scope, "hidden"),
            NameLookup::NotFound
        );
        let binding = declarations.binding(binding_id).unwrap();
        assert!(matches!(binding.name(), DeclName::Anonymous));
        assert_eq!(binding.outermost_content(), indexed.function_content());
        assert_eq!(
            declarations
                .content(indexed.function_content())
                .unwrap()
                .binding(),
            binding_id
        );
    }

    #[test]
    fn synthesized_this_extends_an_existing_generic_telescope() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function("func ProtocolProbe() -> Int32 { return 0 }\n");
        let anchor = function.name().span();
        let indexed = declarations.index_function(0, &function);
        let parent = indexed.binding();
        let generic_content = wrap_function_in_empty_generic(&mut declarations, indexed);
        let prior_scope = declarations.module_scope();

        let this_binding_id = declarations.append_synthesized_generic_parameter(
            generic_content,
            parent,
            SynthesizedDeclRole::InterfaceThisParameter,
            "This",
            Some(anchor),
        );

        let this_binding = declarations.binding(this_binding_id).unwrap();
        assert_eq!(this_binding.name().text(), Some("This"));
        assert_eq!(this_binding.name().written_span(), None);
        let DeclOrigin::Synthesized(synthesized) = this_binding.origin() else {
            panic!("the implicit `This` parameter should retain synthesized provenance");
        };
        assert_eq!(synthesized.parent(), parent);
        assert_eq!(
            synthesized.role(),
            SynthesizedDeclRole::InterfaceThisParameter
        );
        assert_eq!(synthesized.diagnostic_anchor(), Some(anchor));
        assert_eq!(
            declarations.declaration_span_for_binding(this_binding_id),
            None
        );
        assert_eq!(
            declarations.diagnostic_span_for_binding(this_binding_id),
            Some(anchor)
        );

        let this_content = declarations
            .content(this_binding.outermost_content())
            .unwrap();
        assert_eq!(this_content.binding(), this_binding_id);
        let DeclContentKind::GenericParameter(this_parameter) = this_content.kind() else {
            panic!("synthesized `This` should participate as a generic parameter");
        };
        assert_eq!(this_parameter.generic_content(), generic_content);
        assert_eq!(this_parameter.ordinal(), 0);
        assert_eq!(this_parameter.annotation_scope(), prior_scope);

        let generic = declarations.content(generic_content).unwrap();
        let DeclContentKind::Generic(generic) = generic.kind() else {
            panic!("the synthesized parameter should extend generic content");
        };
        assert_eq!(generic.parameters(), &[this_binding_id]);
        let visible_scope = generic.parameter_scope();
        assert_ne!(visible_scope, prior_scope);
        assert_eq!(this_binding.containing_scope(), visible_scope);
        assert_eq!(
            declarations.scope(visible_scope).unwrap().parent(),
            Some(prior_scope)
        );
        assert_eq!(
            declarations.lookup(prior_scope, "This"),
            NameLookup::NotFound
        );
        let NameLookup::Unique(candidate) = declarations.lookup(visible_scope, "This") else {
            panic!("the new telescope prefix should expose synthesized `This`");
        };
        assert_eq!(
            candidate.declaration().content(),
            this_binding.outermost_content()
        );
    }

    #[test]
    fn synthesized_binding_without_an_anchor_inherits_its_parent_anchor() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function("func ProtocolProbe() -> Int32 { return 0 }\n");
        let parent_anchor = function.name().span();
        let indexed = declarations.index_function(0, &function);
        let parent = indexed.binding();
        let generic_content = wrap_function_in_empty_generic(&mut declarations, indexed);

        let this_binding = declarations.append_synthesized_generic_parameter(
            generic_content,
            parent,
            SynthesizedDeclRole::InterfaceThisParameter,
            "This",
            None,
        );

        let DeclOrigin::Synthesized(origin) = declarations.binding(this_binding).unwrap().origin()
        else {
            panic!("the implicit `This` parameter should retain synthesized provenance");
        };
        assert_eq!(origin.diagnostic_anchor(), None);
        assert_eq!(
            declarations.diagnostic_span_for_binding(this_binding),
            Some(parent_anchor)
        );
    }

    #[test]
    fn malformed_synthesized_parameter_name_is_rejected_before_inventory_mutation() {
        let (_, mut declarations) = declaration_index();
        let function = parse_function("func ProtocolProbe() -> Int32 { return 0 }\n");
        let indexed = declarations.index_function(0, &function);
        let parent = indexed.binding();
        let generic_content = wrap_function_in_empty_generic(&mut declarations, indexed);
        let scope_count = declarations.scopes.len();
        let binding_count = declarations.bindings.len();
        let content_count = declarations.contents.len();
        let (parameters, parameter_scope) = {
            let DeclContentKind::Generic(generic) =
                declarations.content(generic_content).unwrap().kind()
            else {
                panic!("the test fixture should expose empty generic content");
            };
            (generic.parameters().to_vec(), generic.parameter_scope())
        };

        let rejected = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            declarations.append_synthesized_generic_parameter(
                generic_content,
                parent,
                SynthesizedDeclRole::InterfaceThisParameter,
                "",
                None,
            );
        }));

        assert!(rejected.is_err());
        assert_eq!(declarations.scopes.len(), scope_count);
        assert_eq!(declarations.bindings.len(), binding_count);
        assert_eq!(declarations.contents.len(), content_count);
        let DeclContentKind::Generic(generic) =
            declarations.content(generic_content).unwrap().kind()
        else {
            panic!("rejection should preserve the generic content kind");
        };
        assert_eq!(generic.parameters(), parameters);
        assert_eq!(generic.parameter_scope(), parameter_scope);
    }

    #[test]
    fn reserved_interface_telescope_this_is_rejected_before_any_inventory_mutation() {
        let (_, mut declarations) = declaration_index();
        let module = parse_module("interface Broken<This: Type> { func value(this) }\n");
        let [DeclarationSyntax::Interface(interface)] = module.declarations() else {
            panic!("test source should contain exactly one interface");
        };
        let written_this = interface
            .generic_parameters()
            .expect("the test interface should have a written telescope")
            .parameters()[0]
            .name()
            .span();

        assert_reserved_interface_this_rejection_is_atomic(
            &mut declarations,
            interface,
            written_this,
        );
    }

    #[test]
    fn reserved_interface_requirement_name_is_rejected_atomically() {
        let (_, mut declarations) = declaration_index();
        let module = parse_module("interface Broken { func This(this) }\n");
        let [DeclarationSyntax::Interface(interface)] = module.declarations() else {
            panic!("test source should contain exactly one interface");
        };
        let [InterfaceRequirementSyntax::Function(requirement)] = interface.body().requirements()
        else {
            panic!("test interface should contain exactly one function requirement");
        };

        assert_reserved_interface_this_rejection_is_atomic(
            &mut declarations,
            interface,
            requirement.signature().name().span(),
        );
    }

    #[test]
    fn reserved_interface_requirement_generic_parameter_is_rejected_atomically() {
        let (_, mut declarations) = declaration_index();
        let module = parse_module("interface Broken { func value<This: Type>(this) }\n");
        let [DeclarationSyntax::Interface(interface)] = module.declarations() else {
            panic!("test source should contain exactly one interface");
        };
        let [InterfaceRequirementSyntax::Function(requirement)] = interface.body().requirements()
        else {
            panic!("test interface should contain exactly one function requirement");
        };
        let written_this = requirement
            .signature()
            .generic_parameters()
            .expect("test requirement should have a local telescope")
            .parameters()[0]
            .name()
            .span();

        assert_reserved_interface_this_rejection_is_atomic(
            &mut declarations,
            interface,
            written_this,
        );
    }

    #[test]
    fn reserved_interface_requirement_parameter_is_rejected_atomically() {
        let (_, mut declarations) = declaration_index();
        let module = parse_module("interface Broken { func value(This: Type) }\n");
        let [DeclarationSyntax::Interface(interface)] = module.declarations() else {
            panic!("test source should contain exactly one interface");
        };
        let [InterfaceRequirementSyntax::Function(requirement)] = interface.body().requirements()
        else {
            panic!("test interface should contain exactly one function requirement");
        };
        let written_this = requirement.signature().parameters().parameters()[0]
            .internal_name()
            .span();

        assert_reserved_interface_this_rejection_is_atomic(
            &mut declarations,
            interface,
            written_this,
        );
    }

    #[test]
    fn implementation_member_validation_mutates_only_once_for_a_valid_member() {
        let (_, mut declarations) = declaration_index();
        let owner_module = parse_module("implement Int32 {}\n");
        let [DeclarationSyntax::Implementation(owner_syntax)] = owner_module.declarations() else {
            panic!("test source should contain exactly one implementation");
        };
        let owner = declarations.index_implementation(0, owner_syntax);
        let owner_content = owner.implementation_content();

        let valid_member = declarations.index_function_in_scope(
            1,
            owner.member_scope(),
            &parse_function("func member() -> Int32 { return 0 }\n"),
        );
        let outer_member =
            declarations.index_function(2, &parse_function("func outer() -> Int32 { return 0 }\n"));
        let nested_module = parse_module("implement Int32 {}\n");
        let [DeclarationSyntax::Implementation(nested_syntax)] = nested_module.declarations()
        else {
            panic!("test source should contain exactly one nested implementation");
        };
        let nested =
            declarations.index_implementation_in_scope(3, owner.member_scope(), nested_syntax);
        let unknown_content = DeclContentID::new(declarations.program, declarations.contents.len());
        let unknown_binding = DeclBindingID::new(declarations.program, declarations.bindings.len());

        assert_eq!(implementation_members(&declarations, owner_content), &[]);

        let error = declarations
            .record_implementation_member(unknown_content, valid_member.binding())
            .unwrap_err();
        assert_eq!(
            error,
            ImplementationMemberError::UnknownImplementation {
                implementation_content: unknown_content,
            }
        );
        assert_eq!(implementation_members(&declarations, owner_content), &[]);

        let error = declarations
            .record_implementation_member(owner_content, unknown_binding)
            .unwrap_err();
        assert_eq!(
            error,
            ImplementationMemberError::UnknownMember {
                member: unknown_binding,
            }
        );
        assert_eq!(implementation_members(&declarations, owner_content), &[]);

        let error = declarations
            .record_implementation_member(owner_content, outer_member.binding())
            .unwrap_err();
        assert_eq!(
            error,
            ImplementationMemberError::MemberOutsideImplementationScope {
                member: outer_member.binding(),
                expected_scope: owner.member_scope(),
                actual_scope: declarations.module_scope(),
            }
        );
        assert_eq!(implementation_members(&declarations, owner_content), &[]);

        let error = declarations
            .record_implementation_member(owner_content, nested.binding())
            .unwrap_err();
        assert_eq!(
            error,
            ImplementationMemberError::AnonymousMember {
                member: nested.binding(),
            }
        );
        assert_eq!(implementation_members(&declarations, owner_content), &[]);

        declarations
            .record_implementation_member(owner_content, valid_member.binding())
            .expect("one named declaration in the member scope should be accepted");
        assert_eq!(
            implementation_members(&declarations, owner_content),
            &[valid_member.binding()]
        );

        let error = declarations
            .record_implementation_member(owner_content, valid_member.binding())
            .unwrap_err();
        assert_eq!(
            error,
            ImplementationMemberError::DuplicateMember {
                member: valid_member.binding(),
            }
        );
        assert_eq!(
            implementation_members(&declarations, owner_content),
            &[valid_member.binding()],
            "duplicate recording must preserve the one valid ownership edge"
        );
    }

    #[test]
    fn substitution_frames_are_structurally_interned_after_atomic_validation() {
        let (types, mut declarations) = declaration_index();
        let function =
            parse_function("func pair<Left: Int32, Right: Int32>() -> Int32 { return 0 }\n");
        let indexed = declarations.index_function(0, &function);
        let generic = declarations.reference_to_content(indexed.generic_content().unwrap());
        let left = CompileTimeNormalForm::Concrete(types.int32_value(1));
        let right = CompileTimeNormalForm::Concrete(types.int32_value(2));

        assert_eq!(declarations.substitution_environment_count(), 1);
        assert!(declarations
            .substitution_environment(declarations.empty_substitutions())
            .unwrap()
            .is_empty());

        let error = declarations
            .intern_substitution_environment(
                generic,
                vec![left.clone()].into_boxed_slice(),
                Box::new([]),
            )
            .unwrap_err();
        assert_eq!(
            error,
            SubstitutionEnvironmentError::WrongArgumentCount {
                generic,
                expected: 2,
                actual: 1,
            }
        );
        assert_eq!(
            declarations.substitution_environment_count(),
            1,
            "a rejected frame must not partially mutate either intern table"
        );

        let concrete_function = declarations.reference_to_content(indexed.function_content());
        let error = declarations
            .intern_substitution_environment(
                concrete_function,
                vec![left.clone(), right.clone()].into_boxed_slice(),
                Box::new([]),
            )
            .unwrap_err();
        assert_eq!(
            error,
            SubstitutionEnvironmentError::ExpectedGenericContent {
                generic: concrete_function,
            }
        );
        assert_eq!(declarations.substitution_environment_count(), 1);

        let foreign_environment = SubstitutionEnvironmentID::new(SemanticProgramID::fresh(), 0);
        assert_eq!(
            declarations.select_content_under_substitutions(
                indexed.generic_content().unwrap(),
                foreign_environment,
            ),
            Err(DeclarationSelectionError::UnknownSubstitutionEnvironment {
                environment: foreign_environment,
            })
        );

        let arguments = vec![left, right].into_boxed_slice();
        let first = declarations
            .intern_substitution_environment(generic, arguments.clone(), Box::new([]))
            .unwrap();
        let repeated = declarations
            .intern_substitution_environment(generic, arguments.clone(), Box::new([]))
            .unwrap();

        assert_eq!(first, repeated);
        assert_eq!(declarations.substitution_environment_count(), 2);
        let frame = declarations.substitution_environment(first).unwrap();
        assert!(!frame.is_empty());
        assert_eq!(frame.parent(), Some(declarations.empty_substitutions()));
        assert_eq!(frame.generic(), Some(generic));
        assert_eq!(frame.arguments(), arguments.as_ref());
        assert_eq!(frame.argument_count(), 2);
        assert!(frame.evidence().is_empty());
    }

    #[test]
    fn substitution_frame_identity_includes_semantically_validated_evidence_tokens() {
        let (types, mut declarations) = declaration_index();
        let indexed = declarations.index_function(
            0,
            &parse_function("func value<T: Type>() -> Int32 { return 0 }\n"),
        );
        let other_indexed = declarations.index_function(
            0,
            &parse_function("func other<U: Type>() -> Int32 { return 0 }\n"),
        );
        let generic = declarations.reference_to_content(indexed.generic_content().unwrap());
        let other_generic =
            declarations.reference_to_content(other_indexed.generic_content().unwrap());
        let arguments = Box::new([CompileTimeNormalForm::Concrete(ConcreteValue::type_value(
            types.int32().type_id(),
        ))]);
        let first_requirement = GenericConformanceRequirementRef::new(generic, 0);
        let second_requirement = GenericConformanceRequirementRef::new(other_generic, 0);
        let first_evidence = Box::new([ConformanceEvidence::Abstract(first_requirement)]);
        let second_evidence = Box::new([ConformanceEvidence::Abstract(second_requirement)]);

        // Proposition agreement is established by the specialization layer;
        // this lower-level test deliberately treats the resulting proof tokens
        // as opaque key material and tests only canonical frame identity.
        let first = declarations
            .intern_substitution_environment(generic, arguments.clone(), first_evidence.clone())
            .unwrap();
        let repeated = declarations
            .intern_substitution_environment(generic, arguments.clone(), first_evidence.clone())
            .unwrap();
        let distinct = declarations
            .intern_substitution_environment(generic, arguments.clone(), second_evidence.clone())
            .unwrap();

        assert_eq!(first, repeated);
        assert_ne!(first, distinct);
        assert_eq!(declarations.substitution_environment_count(), 3);
        assert_eq!(
            declarations
                .substitution_environment(first)
                .unwrap()
                .evidence(),
            first_evidence.as_ref()
        );
        assert_eq!(
            declarations
                .substitution_environment(distinct)
                .unwrap()
                .evidence(),
            second_evidence.as_ref()
        );

        let count_before_rejection = declarations.substitution_environment_count();
        let foreign =
            ConformanceEvidence::Concrete(ConformanceWitnessID::new(SemanticProgramID::fresh(), 0));
        assert_eq!(
            declarations
                .intern_substitution_environment(generic, arguments.clone(), Box::new([foreign]))
                .unwrap_err(),
            SubstitutionEnvironmentError::ForeignConformanceEvidence { evidence_index: 0 }
        );

        let ordinary = declarations.reference_to_content(indexed.function_content());
        let malformed =
            ConformanceEvidence::Abstract(GenericConformanceRequirementRef::new(ordinary, 0));
        assert_eq!(
            declarations
                .intern_substitution_environment(generic, arguments, Box::new([malformed]))
                .unwrap_err(),
            SubstitutionEnvironmentError::ExpectedAbstractRequirementGeneric {
                requirement: GenericConformanceRequirementRef::new(ordinary, 0),
            }
        );
        assert_eq!(
            declarations.substitution_environment_count(),
            count_before_rejection,
            "foreign and malformed evidence must be rejected before arena mutation"
        );
    }

    #[test]
    fn nested_frames_substitute_parameters_by_exact_binder_and_ordinal() {
        let (types, mut declarations) = declaration_index();
        let outer = declarations.index_function(
            0,
            &parse_function("func outer<N: Int32>() -> Int32 { return 0 }\n"),
        );
        let inner = declarations.index_function(
            1,
            &parse_function("func inner<N: Int32>() -> Int32 { return 0 }\n"),
        );
        let outer_generic_id = outer.generic_content().unwrap();
        let inner_generic_id = inner.generic_content().unwrap();
        let outer_parameter_id = generic_parameter_content(&declarations, outer_generic_id, 0);
        let inner_parameter_id = generic_parameter_content(&declarations, inner_generic_id, 0);
        let outer_generic = declarations.reference_to_content(outer_generic_id);
        let outer_parameter = declarations.reference_to_content(outer_parameter_id);
        let outer_argument = CompileTimeNormalForm::Concrete(types.int32_value(4));
        let inner_argument = CompileTimeNormalForm::Concrete(types.int32_value(8));

        let outer_environment = declarations
            .intern_substitution_environment(
                outer_generic,
                vec![outer_argument.clone()].into_boxed_slice(),
                Box::new([]),
            )
            .unwrap();
        let inner_generic = declarations
            .select_content_under_substitutions(inner_generic_id, outer_environment)
            .unwrap();
        let inner_parameter = declarations
            .select_content_under_substitutions(inner_parameter_id, outer_environment)
            .unwrap();
        let inner_environment = declarations
            .intern_substitution_environment(
                inner_generic,
                vec![inner_argument.clone()].into_boxed_slice(),
                Box::new([]),
            )
            .unwrap();

        assert_eq!(
            declarations
                .substitution_for_generic_parameter(inner_environment, inner_parameter)
                .unwrap(),
            Some(&inner_argument)
        );
        assert_eq!(
            declarations
                .substitution_for_generic_parameter(inner_environment, outer_parameter)
                .unwrap(),
            Some(&outer_argument),
            "the parent chain must preserve substitutions for outer binders"
        );
        assert_eq!(
            declarations
                .substitution_for_generic_parameter(
                    inner_environment,
                    declarations.reference_to_content(inner_parameter_id),
                )
                .unwrap(),
            None,
            "the same content beneath a different environment is a different binder"
        );

        let selected_inner_content = declarations
            .select_content_under_substitutions(inner.function_content(), inner_environment)
            .unwrap();
        assert_eq!(selected_inner_content.substitutions(), inner_environment);
        assert_eq!(
            declarations
                .content(selected_inner_content.content())
                .unwrap()
                .outer_content(),
            Some(inner_generic_id),
            "selection must not reinterpret content wrapping as a namespace path"
        );
    }

    fn assert_prelude_binding(
        declarations: &DeclarationIndex,
        binding: DeclBindingID,
        expected_code_block_index: usize,
    ) {
        let binding = declarations
            .binding(binding)
            .expect("a tested prelude binding should resolve");
        let DeclOrigin::Prelude(syntax) = binding.origin() else {
            panic!("a written prelude declaration should retain prelude provenance");
        };
        assert_eq!(
            declarations
                .syntax(syntax)
                .expect("prelude provenance should retain indexed syntax")
                .origin()
                .code_block_index(),
            expected_code_block_index,
        );
    }

    fn assert_function_written_in_prelude(
        declarations: &DeclarationIndex,
        indexed: IndexedFunctionDeclaration,
        code_block_index: usize,
    ) {
        assert_prelude_binding(declarations, indexed.binding(), code_block_index);
        if let Some(generic_content) = indexed.generic_content() {
            let DeclContentKind::Generic(generic) = declarations
                .content(generic_content)
                .expect("a generic prelude function should retain generic content")
                .kind()
            else {
                panic!("the function's outer content should be generic");
            };
            for parameter in generic.parameters() {
                assert_prelude_binding(declarations, *parameter, code_block_index);
            }
        }

        let DeclContentKind::Function(function) = declarations
            .content(indexed.function_content())
            .expect("a prelude function should retain callable content")
            .kind()
        else {
            panic!("the indexed function should expose callable content");
        };
        for parameter in function.parameters() {
            assert_prelude_binding(declarations, *parameter, code_block_index);
        }
    }

    fn assert_interface_written_in_prelude(
        declarations: &DeclarationIndex,
        indexed: &IndexedInterfaceDeclaration,
        code_block_index: usize,
    ) {
        assert_prelude_binding(declarations, indexed.binding(), code_block_index);
        let this_binding = declarations
            .binding(indexed.this_parameter())
            .expect("an interface should retain synthesized `This`");
        let DeclOrigin::Synthesized(this_origin) = this_binding.origin() else {
            panic!("the interface subject should remain compiler-synthesized");
        };
        assert_eq!(this_origin.parent(), indexed.binding());
        assert_eq!(
            this_origin.role(),
            SynthesizedDeclRole::InterfaceThisParameter,
        );

        for parameter in indexed.written_parameters() {
            assert_prelude_binding(declarations, *parameter, code_block_index);
        }
        for (requirement, exposed_content) in indexed
            .requirement_bindings()
            .iter()
            .zip(indexed.requirement_contents())
        {
            assert_prelude_binding(declarations, *requirement, code_block_index);
            let mut callable_content = *exposed_content;
            if let DeclContentKind::Generic(generic) = declarations
                .content(callable_content)
                .expect("a requirement's exposed content should resolve")
                .kind()
            {
                for parameter in generic.parameters() {
                    assert_prelude_binding(declarations, *parameter, code_block_index);
                }
                callable_content = generic.inner_content();
            }
            let DeclContentKind::FunctionRequirement(requirement) = declarations
                .content(callable_content)
                .expect("a requirement should retain callable content")
                .kind()
            else {
                panic!("interface requirement content should be callable");
            };
            for parameter in requirement.parameters() {
                assert_prelude_binding(declarations, *parameter, code_block_index);
            }
        }
    }

    fn assert_implementation_written_in_prelude(
        declarations: &DeclarationIndex,
        indexed: IndexedImplementationDeclaration,
        code_block_index: usize,
    ) {
        assert_prelude_binding(declarations, indexed.binding(), code_block_index);
        let Some(generic_content) = indexed.generic_content() else {
            return;
        };
        let DeclContentKind::Generic(generic) = declarations
            .content(generic_content)
            .expect("a generic prelude implementation should retain its telescope")
            .kind()
        else {
            panic!("the implementation's exposed content should be generic");
        };
        for parameter in generic.parameters() {
            assert_prelude_binding(declarations, *parameter, code_block_index);
        }
    }

    fn parse_function(text: &str) -> FunctionDeclarationSyntax {
        let module = parse_module(text);
        let [DeclarationSyntax::Function(function)] = module.declarations() else {
            panic!("test source should contain exactly one function");
        };

        function.as_ref().clone()
    }

    fn parse_struct(text: &str) -> StructDeclarationSyntax {
        let module = parse_module(text);
        let [DeclarationSyntax::Struct(structure)] = module.declarations() else {
            panic!("test source should contain exactly one struct");
        };

        structure.as_ref().clone()
    }

    fn generic_parameter_syntax(
        function: &FunctionDeclarationSyntax,
    ) -> &[lace_syntax::GenericParameterSyntax] {
        function
            .generic_parameters()
            .expect("test function should be generic")
            .parameters()
    }

    fn generic_parameter_content(
        declarations: &DeclarationIndex,
        generic_id: DeclContentID,
        ordinal: usize,
    ) -> DeclContentID {
        let generic = declarations.content(generic_id).unwrap();
        let DeclContentKind::Generic(generic_kind) = generic.kind() else {
            panic!("test declaration should expose generic content");
        };
        let parameter_binding = declarations
            .binding(generic_kind.parameters()[ordinal])
            .unwrap();
        parameter_binding.outermost_content()
    }

    fn assert_reserved_interface_this_rejection_is_atomic(
        declarations: &mut DeclarationIndex,
        interface: &InterfaceDeclarationSyntax,
        expected_span: Span,
    ) {
        let inventory_shape = (
            declarations.syntaxes.len(),
            declarations.scopes.len(),
            declarations.bindings.len(),
            declarations.contents.len(),
            declarations.implementation_bindings.clone(),
            declarations.conformance_implementation_bindings.clone(),
        );

        let error = declarations.index_interface(23, interface).unwrap_err();

        assert_eq!(
            error,
            ReservedInterfaceThisBinding {
                span: expected_span,
            }
        );
        assert_eq!(
            (
                declarations.syntaxes.len(),
                declarations.scopes.len(),
                declarations.bindings.len(),
                declarations.contents.len(),
                declarations.implementation_bindings.clone(),
                declarations.conformance_implementation_bindings.clone(),
            ),
            inventory_shape,
            "a rejected interface must not leave any partially indexed identity or inventory entry"
        );
        assert_eq!(
            declarations.lookup(declarations.module_scope(), "Broken"),
            NameLookup::NotFound
        );
    }

    fn implementation_members(
        declarations: &DeclarationIndex,
        implementation_content: DeclContentID,
    ) -> &[DeclBindingID] {
        let content = declarations
            .content(implementation_content)
            .expect("test implementation content should remain indexed");
        let DeclContentKind::Implementation(implementation) = content.kind() else {
            panic!("test content should remain an implementation");
        };

        implementation.direct_members()
    }

    fn wrap_function_in_empty_generic(
        declarations: &mut DeclarationIndex,
        indexed: IndexedFunctionDeclaration,
    ) -> DeclContentID {
        let generic_content = DeclContentID::new(declarations.program, declarations.contents.len());
        declarations.bindings[indexed.binding().index()].outermost_content = generic_content;
        declarations.contents[indexed.function_content().index()].outer_content =
            Some(generic_content);
        declarations.contents.push(DeclContent {
            binding: indexed.binding(),
            outer_content: None,
            kind: DeclContentKind::Generic(GenericDeclContent {
                parameters: Vec::new(),
                parameter_scope: indexed.signature_scope(),
                inner_content: indexed.function_content(),
            }),
        });

        generic_content
    }

    fn parse_module(text: &str) -> ModuleSyntax {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("declarations-test.lace", text);
        let source = sources.source(source_id).expect("test source should exist");
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the whole test source should form a valid span");
        let lexed_code_block =
            lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
        let chunks = lace_literate::chunk_code_block(&lexed_code_block);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));

        lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk)
            .expect("test source should parse as a module")
    }
}
